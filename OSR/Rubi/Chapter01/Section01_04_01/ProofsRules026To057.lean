module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.ProofsRules001To026ByRewriting
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.OppositeArguments
import OSR.Toolkit.RealRule
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07.conditions rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07.body rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07.result rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07.integrals := by
  refine L.reduction_holds (derivative% rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2,
      env "b2" = b2 at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H8)).2 (by linear_combination hq1)
  obtain rfl : m = 2 * n - 1 := by linear_combination hq2
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n - 1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1) (r := P.pow
      (-(a2 * b1) / b2 + b1 * P.pow x n) p * (-(a2 * b1) / b2 + b1 * P.pow x n)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1) (r := P.pow (a2 + b2 * P.pow x n) p *
      (a2 + b2 * P.pow x n)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1 + -1) (r := P.pow
      (-(a2 * b1) / b2 + b1 * P.pow x n) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1 + -1) (r := P.pow
      (a2 + b2 * P.pow x n) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : 2 * b1 * b2 * n * (p + 1) ≠ 0 := by
    rw [show 2 * b1 * b2 * n * (p + 1) = 2 * b1 * b2 * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H8)) (H5)) (hn1)
  refine ⟨⟨⟨⟨H10, hp3.1⟩, H10, hp4.1⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x n = X1 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X2 at *
  generalize P.pow (a2 + b2 * X1) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07_holds_real : rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07.HoldsForAllExponents .real := (rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07_holds_complex : rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    (rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm.conditions rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm.body rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm.result
        rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm, rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedFormCopyFrom01_01_01_07, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, List.cons_append,
      List.nil_append] at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2,
      env "b2" = b2 at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H8)).2 (by linear_combination hq1)
  obtain rfl : m = 2 * n - 1 := by linear_combination hq2
  obtain ⟨⟨H16, H17, H18⟩, H19, H20⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n - 1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H17 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H17 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1) (r := P.pow
      (-(a2 * b1) / b2 + b1 * P.pow x n) p * (-(a2 * b1) / b2 + b1 * P.pow x n)) 1 1 H18 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1) (r := P.pow (a2 + b2 * P.pow x n) p *
      (a2 + b2 * P.pow x n)) 1 1 H20 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1 + -1) (r := P.pow
      (-(a2 * b1) / b2 + b1 * P.pow x n) p) 1 0 H18 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1 + -1) (r := P.pow
      (a2 + b2 * P.pow x n) p) 1 0 H20 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : 2 * b1 * b2 * n * (p + 1) ≠ 0 := by
    rw [show 2 * b1 * b2 * n * (p + 1) = 2 * b1 * b2 * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H8)) (H5)) (hn1)
  refine ⟨⟨⟨⟨H17, hp3.1⟩, H17, hp4.1⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H17)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x n = X1 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X2 at *
  generalize P.pow (a2 + b2 * X1) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm_holds_real : rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm.HoldsForAllExponents .real :=
    (rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm_holds_complex : rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    (rubi01_04_01Rule026XPowerTimesTwoBinomialPowersClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

/-- 1.4.1 #57 where `c + d x ^ n` is positive. -/
def rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate : CalculusRule := {rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting with
  id := rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.id ++ "Nondegenerate"
  conditions := rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.conditions ++ [.or (.int (.var "p")) (.gt (.var "d") (.int 0)),
    .or (.int (.var "p")) (.ge (.var "c") (.int 0)),
    .or (.int (.var "p")) (.or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int
        (-1))))))]}

/-- 1.4.1 #57 over `ℂ` where `c + d x ^ n` is not on the branch cut of the power. -/
def rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCuts : CalculusRule := {rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting with
  id := rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.id ++ "AwayFromBranchCuts"
  conditions := rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "n") (.int 0),
    .or (.int (.var "p")) (.or (.gt (.pow (.var "d") (.int 2)) (.int 0))
      (.gt (.int 0) (.pow (.var "d") (.int 2))))]
  offCutComplex := [.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))]}

def rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCuts.heads rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env hcs t hF hD => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have c0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hcs _ (List.mem_of_getElem? (i := 0) rfl))
  have c1 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hcs _ (List.mem_of_getElem? (i := 1) rfl))
  have c2 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hcs _ (List.mem_of_getElem? (i := 2) rfl))
  have c4 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hcs _ (List.mem_of_getElem? (i := 4) rfl))
  clear hcs
  simp only [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCuts, rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, List.mem_singleton, forall_eq, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF hD ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at c0 c1 c2 c4 hF hD ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p, env "u" = u at *
  obtain ⟨⟨hn, -⟩, hp⟩ := hF
  have cut : (¬ ∃ k : ℤ, p = k) → ∀ {z : ℂ}, c + d * z ∈ Complex.slitPlane →
      e * (a + b * z) * (c + d * z)⁻¹ ∈ Complex.slitPlane → e * (a + b * z) ∈ Complex.slitPlane ∧
        (e * (a + b * z) * (c + d * z)⁻¹) ^ p =
          (e * (a + b * z)) ^ p * ((c + d * z) ^ p)⁻¹ := by
    intro hi z hz h
    have real : ∀ {z : ℂ}, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun h =>
      Complex.ext rfl (by simpa using h)
    have hq := real (z := b * d * e) (by simpa using c0.2.1)
    have hr := real (z := c + -(a * d * b⁻¹)) (by simpa using c1.2.2.1)
    have hr0 : 0 < (c + -(a * d * b⁻¹)).re := by simpa using c1.2.2.2
    have hq0 : 0 < (b * d * e).re := by simpa using c0.2.2
    have hd := real (z := d ^ 2) ((c4.resolve_left hi).elim (fun h => h.2.1) fun h => h.1)
    generalize (c + -(a * d * b⁻¹)).re = r at *
    generalize (b * d * e).re = q at *
    generalize (d ^ 2).re = m at *
    have hm : (m : ℂ) ≠ 0 := hd ▸ pow_ne_zero 2 c2
    have e1 : e * (a + b * z) = ((q / m : ℝ) : ℂ) * (c + d * z - r) := by
      rw [Complex.ofReal_div, ← hq, ← hd, ← hr]
      have := c1.1
      field_simp
      ring
    rw [e1] at h ⊢
    exact cpow_shifted_div_eq_cpow_div_cpow (div_ne_zero hq0.ne' (by exact_mod_cast hm)) hr0 p hz h
  have key : ∀ z : ℂ, c + d * z ∈ Complex.slitPlane →
      (powerAwayFromLogCut E).powDefined (e * (a + b * z) * (c + d * z)⁻¹) p →
      (powerAwayFromLogCut E).powDefined (a * e + b * e * z) p ∧
        (powerAwayFromLogCut E).powDefined (c + d * z) p ∧ (powerAwayFromLogCut E).pow (c + d * z) p ≠ 0 ∧
        (powerAwayFromLogCut E).pow (e * (a + b * z) * (c + d * z)⁻¹) p =
          (powerAwayFromLogCut E).pow (a * e + b * e * z) p * ((powerAwayFromLogCut E).pow (c + d * z) p)⁻¹ := by
    intro z hz h
    have eN : a * e + b * e * z = e * (a + b * z) := by ring
    have k₁ : (powerAwayFromLogCut E).powDefined (c + d * z) p := .inl hz
    refine ⟨?_, k₁, L.alg.ne_zero _ _ k₁, ?_⟩ <;> rw [eN]
    · by_cases hi : ∃ k : ℤ, p = k
      · exact .inr ⟨left_ne_zero_of_mul (L.pow.ne_zero _ _ h), hi⟩
      · exact .inl (cut hi hz (h.resolve_right fun h' => hi h'.2)).1
    · by_cases hi : ∃ k : ℤ, p = k
      · obtain ⟨k, rfl⟩ := hi
        simp only [L.pow.pow_int, mul_zpow, inv_zpow]
      · exact (cut hi hz (h.resolve_right fun h' => hi h'.2)).2
  refine ⟨⟨⟨hn, ?_⟩, ⟨hn, ?_⟩, ?_⟩, fun Φ hΦ => ?_⟩
  · filter_upwards [hp, hD] with v h1 h2 using (key _ h2 h1).1
  · filter_upwards [hp, hD] with v h1 h2 using (key _ h2 h1).2.1
  · filter_upwards [hp, hD] with v h1 h2 using (key _ h2 h1).2.2.1
  · rw [(key _ hD.self_of_nhds hp.self_of_nhds).2.2.2, ← mul_assoc]
    simpa [assignmentWithIntegralValues] using hΦ

theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCuts.heads rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts

theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_real : rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate, rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
      Expr.closed] at hc hF ⊢
  obtain ⟨-, -, h1, h2, h3⟩ := hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p, env "u" = u at *
  obtain ⟨⟨hn, hD⟩, hp⟩ := hF
  have eN : a * e + b * e * PowerExtension.real.pow x n = e * (a + b * PowerExtension.real.pow x n) := by ring
  rw [eN]
  by_cases hi : ∃ k : ℤ, p = k
  · have h0 := left_ne_zero_of_mul (PowerDerivativeLaws.real.ne_zero _ _ hp)
    obtain ⟨k, rfl⟩ := hi
    refine ⟨⟨⟨hn, PowerDerivativeLaws.real.int_defined _ k h0⟩, ⟨hn, PowerDerivativeLaws.real.int_defined _ k hD⟩, ?_⟩,
        ?_⟩
    · rw [PowerDerivativeLaws.real.pow_int]
      exact zpow_ne_zero k hD
    · simp only [PowerDerivativeLaws.real.pow_int, mul_zpow, inv_zpow]
      ring
  · have h1 : 0 < d := h1.resolve_left hi
    have h2 : 0 ≤ c := (h2.resolve_left hi).elim (fun h => le_of_lt h) fun h => h.ge
    have h3 := h3.resolve_left hi
    have hx : 0 < PowerExtension.real.pow x n := by
      rcases hn with hx | ⟨hx, j, rfl⟩
      · exact Real.rpow_pos_of_pos hx n
      · obtain ⟨k, hk⟩ := h3.resolve_left fun h => h j rfl
        have : j = k + k := by
          have : (j : ℝ) = k + k := by linarith
          exact_mod_cast this
        rw [PowerDerivativeLaws.real.pow_int]
        exact Even.zpow_pos ⟨k, this⟩ hx
    generalize PowerExtension.real.pow x n = z at *
    have hD' : 0 < c + d * z := by positivity
    have hq := hp.resolve_right fun h => hi h.2
    have hN : 0 < e * (a + b * z) := (pos_iff_pos_of_mul_pos hq).2 (inv_pos.2 hD')
    refine ⟨⟨⟨hn, .inl hN⟩, ⟨hn, .inl hD'⟩, (Real.rpow_pos_of_pos hD' p).ne'⟩, ?_⟩
    simp only [RealRule.real_extension_pow_eq_rpow]
    rw [Real.mul_rpow hN.le (inv_pos.2 hD').le, Real.inv_rpow hD'.le]
    ring

end OSR.Rubi
