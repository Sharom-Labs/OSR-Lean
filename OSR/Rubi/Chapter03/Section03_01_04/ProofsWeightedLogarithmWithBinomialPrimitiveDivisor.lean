module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
public import OSR.Toolkit.MonomialLogCut
public import OSR.Toolkit.ReductionScale
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Binomial-weighted monomial logarithms: the balanced primitive -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor : CalculusRule := { rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor"
    conditions := [.eq (.var "m") (.app2 .sub (.var "r") (.int 1)),
      .or (.int (.var "m")) (.gt (.var "f") (.int 0)),
      .ne (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int 0),
      monomialLogChart] }

def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.heads : List HeadSemantics := []

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.conditions rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.body rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.result rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm, sub_eq_add_neg] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "r" = r, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, Ho1, hn2, -⟩ := hc
  obtain ⟨⟨H12, H13, H14⟩, ⟨H15, H16⟩, H17⟩ := hF
  have hp2 := L.shift (v := x) (e := r + -1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hsd1 := S.scale (f) (x) _ Ho1 (left_ne_zero_of_mul (L.pow.ne_zero _ _ H12)) hp2.1
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 hp2.1
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hp5 := L.shift (v := d + e * P.pow x r) (e := q + 1) (r := P.pow (d + e * P.pow x r) q
      * (d + e * P.pow x r)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := d + e * P.pow x r) (e := q + 1 + -1) (r := P.pow (d + e
      * P.pow x r) q) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow.shift_defined _ _ (-1) H17
  have hp8 := L.pow.pow_eq_pow_mul_zpow (-1) (L.pow.ne_zero _ _ H17)
    (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)
  simp only [Int.cast_neg, Int.cast_one] at hp7
  simp only [zpow_neg, zpow_one] at hp8
  simp only [hp5.2, hp6.2, neg_mul, one_mul, hp8]
  have hn1 : q + 1 ≠ 0 := right_ne_zero_of_mul hn2
  have he0 := left_ne_zero_of_mul (left_ne_zero_of_mul hn2)
  have hr0 := right_ne_zero_of_mul (left_ne_zero_of_mul hn2)
  refine ⟨⟨⟨⟨H13, hp5.1⟩, ⟨H15, H16⟩, hp7⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨⟨⟨hsc1.1, H13, hp5.1⟩,
      ⟨H15, H16⟩, H17⟩, hn2⟩, hsc1.1, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H16 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (d + e * P.pow x r) q * P.pow (a + b * I.ln (c * P.pow x n)) p)) ((L.alg.mul_base _ _ _ Ho1 H12 hp2.1).2.trans (by rw [hp2.2])) ?_
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H16)
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H15)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H17)
  generalize P.pow x r = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (f * x) (r + -1 * 1) = X3 at *
  generalize P.pow f (r + -1 * 1) = X4 at *
  generalize I.ln (c * X2) = X5 at *
  generalize P.pow (d + e * X1) q = X6 at *
  generalize P.pow (a + b * I.ln (c * X2)) p = X7 at *
  generalize eD1 : a + b * I.ln (c * X2) = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.heads], fun E _ =>
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.heads])
    (fun E _ => by
      refine monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env h =>
        monomial_log_chart_slit E env (h _ (by simp [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor]))
      simp only [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, DefinedWithPowers, evalWithPowers, Function.update_self,
        Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
        Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true, PowerExtension.complexWithHeads] at h
      exact ⟨by tauto, by tauto⟩)
    fun E _ => rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisorWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.withConstantsOffCut with id := "integration.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisorWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisorWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisorWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.heads

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisorWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisorWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisorWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor.heads]) rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor_holds_off_all_cuts

def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor : CalculusRule := { rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor with
    id := "integration.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor"
    legacyId := rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.legacyId
    provenance := rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.provenance }

def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor.heads : List HeadSemantics := []

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor_holds_real :
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor.heads .real :=
  rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor_holds_real

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor_holds_off_all_cuts :
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor.HoldsOffAllCutsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor.heads .complex :=
  rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor_holds_off_all_cuts

open OSR.Calculus in
/-- `rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisorWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor.withConstantsOffCut with id := "integration.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisorWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisorWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisorWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor.heads

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisorWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisorWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisorWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor.heads]) rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05WithBinomialPrimitiveDivisor_holds_off_all_cuts

def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor : CalculusRule := { rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor with
    id := "integration.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor"
    legacyId := rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.legacyId
    provenance := rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.provenance }

def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor.heads : List HeadSemantics := []

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor_holds_real :
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor.heads .real :=
  rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor_holds_real

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor_holds_off_all_cuts :
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor.HoldsOffAllCutsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor.heads .complex :=
  rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor_holds_off_all_cuts

open OSR.Calculus in
/-- `rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisorWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor.withConstantsOffCut with id := "integration.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisorWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisorWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisorWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor.heads

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisorWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisorWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisorWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor.heads]) rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithBinomialPrimitiveDivisor_holds_off_all_cuts

def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor : CalculusRule := { rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor with
    id := "integration.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor"
    legacyId := rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.legacyId
    provenance := rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.provenance }

def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor.heads : List HeadSemantics := []

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor_holds_real :
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor.heads .real :=
  rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor_holds_real

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor_holds_off_all_cuts :
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor.HoldsOffAllCutsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor.heads .complex :=
  rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionWithBinomialPrimitiveDivisor_holds_off_all_cuts

open OSR.Calculus in
/-- `rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisorWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor.withConstantsOffCut with id := "integration.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisorWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisorWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisorWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor.heads

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisorWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisorWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisorWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor.heads]) rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6WithBinomialPrimitiveDivisor_holds_off_all_cuts

end OSR.Rubi
