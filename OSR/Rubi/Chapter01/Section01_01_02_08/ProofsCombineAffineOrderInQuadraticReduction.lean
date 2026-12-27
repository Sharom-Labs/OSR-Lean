module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.RadicandsFromConditions
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Transfer the monomial order to the affine power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

abbrev QuadraticAffineOrderTransfer (P : PowerExtension I) : Prop :=
  ∀ {u m n : 𝕜}, P.powDefined u n → ((∃ j : ℤ, m = j) ∨ ¬ ∃ j : ℤ, n = j) → P.powDefined u m

private theorem transfer_real : QuadraticAffineOrderTransfer PowerExtension.real := by
  intro u m n hn hm
  rcases hn with hp | ⟨hu, hj⟩
  · exact .inl hp
  · exact .inr ⟨hu, hm.resolve_right (not_not_intro hj)⟩

private theorem transfer_complex : QuadraticAffineOrderTransfer PowerExtension.complex := by
  intro u m n hn hm
  rcases hn with hp | ⟨hu, hj⟩
  · exact .inl hp
  · exact .inr ⟨hu, hm.resolve_right (not_not_intro hj)⟩

private theorem transfer_turned (E : HeadInterpretation ℂ) (δ : ℝ) : QuadraticAffineOrderTransfer (PowerExtension.turned E δ) := by
  intro u m n hn hm
  rcases hn with hp | ⟨hu, hj⟩
  · exact .inl hp
  · exact .inr ⟨hu, hm.resolve_right (not_not_intro hj)⟩

/-- A zero summand records the other exponent used on the affine factor. -/
private def affineDomainBody (F : Expr) : Expr := .app2 .add F
  (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")))

private theorem affineDomainBody_value {I : FieldInterpretation ℂ} {P : PowerExtension I}
    (env : String → ℂ) (F : Expr) : evalWithPowers I P env (affineDomainBody F) = evalWithPowers I P env F := by
  simp [affineDomainBody, evalWithPowers]

/-- Retain the algebraic balance and definedness conditions of the recurrence. -/
def rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains : CalculusRule :=
  { rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:132"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0), .ne (.var "b") (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n"))
        (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
      .defined (.pow (.var "d") (.var "m")), .or (.int (.var "m")) (.nint (.var "n"))] }

/-- No additional heads are used. -/
def rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (transfer : QuadraticAffineOrderTransfer P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.conditions rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.body rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.result rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains, rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, Bool.and_false, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨hbal, hb, hs, hd, hg⟩ := hc
  obtain ⟨⟨hX, hC⟩, hQ⟩ := hF
  have hCm := transfer hC hg
  have happ := L.alg.add (c+d*x) m n hCm hC
  have hp2 := L.shift (v := c+d*x) (e := m+n + -1*1)
    (r := (P.pow (c+d*x) m * P.pow (c+d*x) n) * (c+d*x)⁻¹) 1 (-1) happ.1 rfl
    (by push_cast; ring) (by rw [happ.2]; simp)
  have hp3 := L.shift (v := a+b*x^2) (e := p+1)
    (r := P.pow (a+b*x^2) p * (a+b*x^2)) 1 1 hQ rfl (by push_cast; ring) (by simp)
  have hp4 := L.shift (v := d) (e := m + -1*1) (r := P.pow d m * d⁻¹) 1 (-1) hd rfl
    (by push_cast; ring) (by simp)
  have hp6 := L.shift (v := c+d*x) (e := m+n + -1*1 + -1)
    (r := (P.pow (c+d*x) m * P.pow (c+d*x) n) * ((c+d*x)^2)⁻¹) 1 (-2) happ.1 rfl
    (by push_cast; ring) (by rw [happ.2]; simp [zpow_neg, zpow_ofNat])
  have hp7 := L.shift (v := a+b*x^2) (e := p+1 + -1) (r := P.pow (a+b*x^2) p) 1 0 hQ rfl
    (by push_cast; ring) (by simp)
  have hp9 := L.shift (v := c+d*x) (e := m + -1*2) (r := P.pow (c+d*x) m * ((c+d*x)^2)⁻¹)
    1 (-2) hCm rfl (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [hp2.2, hp3.2, hp4.2, hp6.2, hp7.2, hp9.2]
  have hd0 := L.pow.ne_zero _ _ hd
  have hdm := L.pow_ne hd
  have hC0 := L.pow.ne_zero _ _ hC
  have hden := mul_ne_zero (mul_ne_zero hb (mul_ne_zero hdm (inv_ne_zero hd0))) hs
  refine ⟨⟨⟨hC, hQ⟩, ⟨⟨hd, hX⟩, hCm⟩, hp9.1⟩, ⟨⟨⟨hp2.1, hp3.1⟩, hp4.1, hden⟩,
    hd, ?_⟩, ?_⟩
  · exact mul_ne_zero hdm hs
  generalize P.pow (a+b*x^2) p = Q
  generalize P.pow x m = X
  generalize P.pow (c+d*x) n = C
  generalize P.pow (c+d*x) m = W
  generalize P.pow d m = D at hdm ⊢
  generalize hL : c+d*x = z at hC0 ⊢
  generalize hS : m+n+2*p+1 = s at hs ⊢
  field_simp
  subst z s
  ring_nf at hbal ⊢
  linear_combination (norm := ring_nf) C * Q * W * (m+n-1) * hbal

theorem rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.heads
      rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.heads], fun E _ =>
    rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_of_laws (InterpretationLaws.realWithHeads E) transfer_real⟩

example :
    let env : String → ℝ := fun k =>
      if k = "a" then -1 else if k = "m" then 1/3 else if k = "n" then 1/2
      else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.body := by
  norm_num [rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains, rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  right
  intro j hj
  have h : (2 : ℝ) * (j : ℝ) = 1 := by linear_combination -2 * hj
  exact (show (2 : ℤ) * j ≠ 1 by omega) (by exact_mod_cast h)

theorem rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.heads
      rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.heads], fun E _ =>
    rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_of_laws (InterpretationLaws.complexWithHeads E) transfer_complex⟩

theorem rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_complex :
  rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.heads .complex := by
  obtain ⟨⟨nC, -⟩, -⟩ := CalculusRule.hasNoConstantArguments_iff.1
    (show rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.hasNoConstantArguments = true by decide)
  refine ⟨rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_off_all_cuts.1, fun E _ => ⟨fun h => absurd rfl h, (fun _ _ _ _ _ h => by cases h), ?_⟩⟩
  refine holdsOnDomain_antiderivRec_of_integrand rfl (fun ρ => affineDomainBody_value ρ _) ?_
    (holdsOnDomain_of_complexRoots nC (by decide)
      (holdsOnDomain_of_turned (ks := []) (by decide) (fun _ _ => integersFollow_nil) fun δ h0 h1 => ?_))
  · intro env hc v hv
    have hg := hc (.or (.int (.var "m")) (.nint (.var "n")))
      (List.mem_of_getLast? (l := rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.conditions) rfl)
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, true_and, and_true] at hg
    simp only [affineDomainBody, rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains, rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, HasValueOffCuts, evalWithPowers,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      List.map_cons, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil,
      String.reduceEq, beq_self_eq_true, Bool.or_true, Bool.false_or, Bool.true_or, Expr.closed, true_and, and_true,
      false_and, false_or, Function.update_self, Function.update_of_ne (by decide : "c" ≠ "x"),
      Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "m" ≠ "x"),
      Function.update_of_ne (by decide : "n" ≠ "x")] at hv ⊢
    have hn : PowerExtension.complex.powDefined (env "c" + env "d" * v) (env "n") := by
      simpa [HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, Expr.closed,
        PowerExtension.complex, PowerExtension.complexWithHeads] using hv.1.2
    have hm : PowerExtension.complex.powDefined (env "c" + env "d" * v) (env "m") :=
      transfer_complex hn (hg.imp (fun ⟨k, h⟩ => ⟨k, (intValue?_eq_some_iff _ _).1 h⟩)
        (fun h ⟨k, e⟩ => h ⟨k, (intValue?_eq_some_iff _ _).2 e⟩))
    refine ⟨hv, ?_⟩
    simpa [HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, Expr.closed,
      PowerExtension.complex, PowerExtension.complexWithHeads] using hm
  · have hr := rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1) (transfer_turned E δ)
    change ReductionHoldsForAllExponents (FieldInterpretation.turned E δ) (PowerExtension.turned E δ) "x"
      rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.conditions (affineDomainBody rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.body)
      rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.result rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.integrals
    intro env hc t hF
    have hh := hr env hc t (hF.mono fun _ hv => hv.1)
    refine ⟨hh.1, fun Φ hΦ => ?_⟩
    obtain ⟨hD, hG⟩ := hh.2 Φ hΦ
    exact ⟨hD, by rw [affineDomainBody_value]; exact hG⟩

example :
    let env : String → ℂ := fun k =>
      if k = "a" then -1 else if k = "m" then 1/3 else if k = "n" then 1/2
      else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.body := by
  norm_num [rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains, rubi01_01_02_08Rule068XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  right
  intro j hj
  have h : (2 : ℂ) * (j : ℂ) = 1 := by linear_combination -2 * hj
  exact (show (2 : ℤ) * j ≠ 1 by omega) (by exact_mod_cast h)

/-- Retain the algebraic balance and definedness conditions of the recurrence. -/
def rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains : CalculusRule :=
  { rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:154"
    conditions := [ .ne (.var "b") (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n"))
        (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
      .defined (.pow (.var "d") (.var "m")), .or (.int (.var "m")) (.nint (.var "n"))] }

/-- No additional heads are used. -/
def rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (transfer : QuadraticAffineOrderTransfer P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.conditions rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.body rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.result rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains, rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, Bool.and_false, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨hb, hs, hd, hg⟩ := hc
  obtain ⟨⟨hX, hC⟩, hQ⟩ := hF
  have hCm := transfer hC hg
  have happ := L.alg.add (c+d*x) m n hCm hC
  have hp2 := L.shift (v := c+d*x) (e := m+n + -1*1)
    (r := (P.pow (c+d*x) m * P.pow (c+d*x) n) * (c+d*x)⁻¹) 1 (-1) happ.1 rfl
    (by push_cast; ring) (by rw [happ.2]; simp)
  have hp3 := L.shift (v := a+b*x^2) (e := p+1)
    (r := P.pow (a+b*x^2) p * (a+b*x^2)) 1 1 hQ rfl (by push_cast; ring) (by simp)
  have hp4 := L.shift (v := d) (e := m + -1*1) (r := P.pow d m * d⁻¹) 1 (-1) hd rfl
    (by push_cast; ring) (by simp)
  have hp6 := L.shift (v := c+d*x) (e := m+n + -1*1 + -1)
    (r := (P.pow (c+d*x) m * P.pow (c+d*x) n) * ((c+d*x)^2)⁻¹) 1 (-2) happ.1 rfl
    (by push_cast; ring) (by rw [happ.2]; simp [zpow_neg, zpow_ofNat])
  have hp7 := L.shift (v := a+b*x^2) (e := p+1 + -1) (r := P.pow (a+b*x^2) p) 1 0 hQ rfl
    (by push_cast; ring) (by simp)
  have hp9 := L.shift (v := c+d*x) (e := m + -1*2) (r := P.pow (c+d*x) m * ((c+d*x)^2)⁻¹)
    1 (-2) hCm rfl (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [hp2.2, hp3.2, hp4.2, hp6.2, hp7.2, hp9.2]
  have hd0 := L.pow.ne_zero _ _ hd
  have hdm := L.pow_ne hd
  have hC0 := L.pow.ne_zero _ _ hC
  have hden := mul_ne_zero (mul_ne_zero hb (mul_ne_zero hdm (inv_ne_zero hd0))) hs
  refine ⟨⟨⟨hC, hQ⟩, ⟨⟨hd, hX⟩, hCm⟩, hp9.1⟩, ⟨⟨⟨hp2.1, hp3.1⟩, hp4.1, hden⟩,
    hd, ?_⟩, ?_⟩
  · exact mul_ne_zero (mul_ne_zero hb hdm) hs
  generalize P.pow (a+b*x^2) p = Q
  generalize P.pow x m = X
  generalize P.pow (c+d*x) n = C
  generalize P.pow (c+d*x) m = W
  generalize P.pow d m = D at hdm ⊢
  generalize hL : c+d*x = z at hC0 ⊢
  generalize hS : m+n+2*p+1 = s at hs ⊢
  field_simp
  subst z s
  ring

theorem rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.heads
      rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.heads], fun E _ =>
    rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_of_laws (InterpretationLaws.realWithHeads E) transfer_real⟩

example :
    let env : String → ℝ := fun k =>
      if k = "a" then -1 else if k = "m" then 1/3 else if k = "n" then 1/2
      else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.body := by
  norm_num [rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains, rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  right
  intro j hj
  have h : (2 : ℝ) * (j : ℝ) = 1 := by linear_combination -2 * hj
  exact (show (2 : ℤ) * j ≠ 1 by omega) (by exact_mod_cast h)

theorem rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.heads
      rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.heads], fun E _ =>
    rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_of_laws (InterpretationLaws.complexWithHeads E) transfer_complex⟩

theorem rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_complex :
  rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.heads .complex := by
  obtain ⟨⟨nC, -⟩, -⟩ := CalculusRule.hasNoConstantArguments_iff.1
    (show rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.hasNoConstantArguments = true by decide)
  refine ⟨rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_off_all_cuts.1, fun E _ => ⟨fun h => absurd rfl h, (fun _ _ _ _ _ h => by cases h), ?_⟩⟩
  refine holdsOnDomain_antiderivRec_of_integrand rfl (fun ρ => affineDomainBody_value ρ _) ?_
    (holdsOnDomain_of_complexRoots nC (by decide)
      (holdsOnDomain_of_turned (ks := []) (by decide) (fun _ _ => integersFollow_nil) fun δ h0 h1 => ?_))
  · intro env hc v hv
    have hg := hc (.or (.int (.var "m")) (.nint (.var "n")))
      (List.mem_of_getLast? (l := rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.conditions) rfl)
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, true_and, and_true] at hg
    simp only [affineDomainBody, rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains, rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, HasValueOffCuts, evalWithPowers,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      List.map_cons, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil,
      String.reduceEq, beq_self_eq_true, Bool.or_true, Bool.false_or, Bool.true_or, Expr.closed, true_and, and_true,
      false_and, false_or, Function.update_self, Function.update_of_ne (by decide : "c" ≠ "x"),
      Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "m" ≠ "x"),
      Function.update_of_ne (by decide : "n" ≠ "x")] at hv ⊢
    have hn : PowerExtension.complex.powDefined (env "c" + env "d" * v) (env "n") := by
      simpa [HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, Expr.closed,
        PowerExtension.complex, PowerExtension.complexWithHeads] using hv.1.2
    have hm : PowerExtension.complex.powDefined (env "c" + env "d" * v) (env "m") :=
      transfer_complex hn (hg.imp (fun ⟨k, h⟩ => ⟨k, (intValue?_eq_some_iff _ _).1 h⟩)
        (fun h ⟨k, e⟩ => h ⟨k, (intValue?_eq_some_iff _ _).2 e⟩))
    refine ⟨hv, ?_⟩
    simpa [HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, Expr.closed,
      PowerExtension.complex, PowerExtension.complexWithHeads] using hm
  · have hr := rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1) (transfer_turned E δ)
    change ReductionHoldsForAllExponents (FieldInterpretation.turned E δ) (PowerExtension.turned E δ) "x"
      rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.conditions (affineDomainBody rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.body)
      rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.result rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.integrals
    intro env hc t hF
    have hh := hr env hc t (hF.mono fun _ hv => hv.1)
    refine ⟨hh.1, fun Φ hΦ => ?_⟩
    obtain ⟨hD, hG⟩ := hh.2 Φ hΦ
    exact ⟨hD, by rw [affineDomainBody_value]; exact hG⟩

example :
    let env : String → ℂ := fun k =>
      if k = "a" then -1 else if k = "m" then 1/3 else if k = "n" then 1/2
      else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains.body := by
  norm_num [rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithCompatiblePowerDomains, rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  right
  intro j hj
  have h : (2 : ℂ) * (j : ℂ) = 1 := by linear_combination -2 * hj
  exact (show (2 : ℤ) * j ≠ 1 by omega) (by exact_mod_cast h)

end OSR.Rubi
