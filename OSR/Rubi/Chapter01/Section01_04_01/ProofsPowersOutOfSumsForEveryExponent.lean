module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules031To033
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowersOfXOutOfSums
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HalfPowerExpansionOnSlit
import OSR.Toolkit.LinearCombinationPowerFactor
import OSR.Toolkit.PowersOfFunctionsOutOfSums

/-!
# Moving a power of `x` out of a power of a sum, for every exponent

Rubi 4.17.3.0 1.4.1 #31, #32 and #33 write `(a x^r + b x^s + …)^p` as `x^(p r) (a + b x^(s - r) + …)^p` for integers `p`. Their variants are for other exponents, too:

* `WithoutSignChange`: over ℝ, where the power that is moved keeps its sign;
* `AbsoluteBases`: over ℝ for every exponent that is not an integer, with absolute values;
* `AwayFromBranchCuts`: over ℂ off the negative real axis, for coefficients that are not negative and exponents between -1 and 1.

The other factor is an arbitrary function of `x`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule under any conditions for which the power of `y` moves out of the power of the sum. -/
theorem rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting_holds_of_moves {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hM : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ y : 𝕜, P.powDefined y (env "r") → P.powDefined y (env "s") →
      PowerMovesOut P y (env "r") (env "a" + env "b" * P.pow y (env "s" + -1 * env "r")) (env "p")) :
    ReductionHoldsForAllExponents I P "x" cs rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.body rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.result rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hM := hM env hc
  simp only [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  have h0 : P.powDefined x (env "r") := by tauto
  have h1 : P.powDefined x (env "s") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s")) (env "p") := by tauto
  have hs : env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") = P.pow x (env "r") * (env "a" + env "b" * P.pow x (env "s" + -1 * env "r")) := by rw [e1]; ring
  rw [hs] at hv ⊢
  obtain ⟨f1, f2, f3⟩ := hM _ h0 h1 hv
  rw [mul_comm (env "r") (env "p")] at f1 f3
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "Fx" [x]) * f3

/-- Over ℝ for every exponent `p`, if the power of `x` that is taken out does not change its sign: one of the exponents is not an integer, or `r` and `p r` are even. -/
def rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange : CalculusRule := { rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting with
  id := rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.id ++ "WithoutSignChange"
  conditions := [.or (.nint (.var "r")) (.or (.nint (.var "s")) (.or (.int (.var "p")) (.int (.app2 .mul (.var "r") (.pow (.int 2) (.int (-1))))))),
    .or (.nint (.var "r")) (.or (.nint (.var "s")) (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.pow (.int 2) (.int (-1)))))))]
  description := "Rubi 4.17.3.0 1.4.1 #31 for every exponent p for which the powers of x keep their sign" }

/-- The heads `rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange` uses, with their registered meanings. -/
def rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.heads : List HeadSemantics := []

theorem rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange_holds_real : rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting_holds_of_moves L ?_
  intro env hc y h0 h1 hv
  simp only [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, true_and, and_true, Int.cast_ofNat, zpow_neg_one, Int.reduceNeg, Int.cast_neg, Int.cast_one] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hy : (∃ k : ℤ, env "p" = k) ∨ 0 < y ∨ (∃ j : ℤ, env "r" = 2 * j) ∧ ∃ j : ℤ, env "r" * env "p" = 2 * j := by
    rcases hc1 with h | h | h | ⟨-, j, hj⟩
    · exact .inr (.inl (pos_of_noninteger_power h0 h))
    · exact .inr (.inl (pos_of_noninteger_power h1 h))
    · exact .inl h
    · rcases hc2 with h | h | h | ⟨-, k, hk⟩
      · exact .inr (.inl (pos_of_noninteger_power h0 h))
      · exact .inr (.inl (pos_of_noninteger_power h1 h))
      · exact .inl h
      · exact .inr (.inr ⟨⟨j, by linear_combination 2 * hj⟩, k, by linear_combination 2 * hk⟩)
  exact powerMovesOut_real_values h0 hy hv

/-- For an exponent `p` that is not an integer, over ℝ: the powers of the absolute values, also where the base is negative. -/
def rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases : CalculusRule := { rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting with
  id := rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.id ++ "AbsoluteBases"
  conditions := [.nint (.var "p")]
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))))]
  description := "Rubi 4.17.3.0 1.4.1 #31 for an exponent p that is not an integer, with absolute values" }

/-- The heads `rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases` uses, with their registered meanings. -/
def rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases_holds_of_absolute_values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (ha : ∀ z, I.fnDefined .abs z)
    (hM : ∀ env : String → 𝕜, (¬∃ k : ℤ, env "p" = k) → ∀ y w : 𝕜, P.powDefined y (env "r") → P.powDefined (P.pow y (env "r") * w) (env "p") →
      P.powDefined (I.fn .abs y) (env "p" * env "r") ∧ P.powDefined (I.fn .abs w) (env "p") ∧
        P.pow (P.pow y (env "r") * w) (env "p") = P.pow (I.fn .abs y) (env "p" * env "r") * P.pow (I.fn .abs w) (env "p")) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.conditions rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.body rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.result rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have h0 : P.powDefined x (env "r") := by tauto
  have h1 : P.powDefined x (env "s") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s")) (env "p") := by tauto
  have hs : env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") = P.pow x (env "r") * (env "a" + env "b" * P.pow x (env "s" + -1 * env "r")) := by rw [e1]; ring
  rw [hs] at hv ⊢
  obtain ⟨g1, g2, g3⟩ := hM env hc _ _ h0 hv
  have g4 := ha x
  have g5 := ha (env "a" + env "b" * P.pow x (env "s" + -1 * env "r"))
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "Fx" [x]) * g3

theorem rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases_holds_real : rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.heads],
    fun E _ => rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases_holds_of_absolute_values (InterpretationLaws.realWithHeads E) (fun _ => trivial) fun env hc y w h1 h2 => ?_⟩
  obtain ⟨f1, f2, f3⟩ := real_pow_mul_eq_abs (p := env "p") h1 (pos_of_noninteger_power h2 hc)
  rw [mul_comm (env "r") (env "p")] at f3
  exact ⟨.inl f1, .inl f2, f3⟩

/-- The two integrands are equal at a point `x` where the power of `x` moves out. -/
theorem rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting_integrand_eq_of_moves {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → 𝕜) (x : 𝕜)
    (hF : TermIsDefined I P (Function.update env "x" x) rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.body)
    (hM : P.powDefined x (env "r") → P.powDefined x (env "s") → PowerMovesOut P x (env "r") (env "a" + env "b" * P.pow x (env "s" + -1 * env "r")) (env "p")) :
    TermIsDefined I P (Function.update env "x" x) (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))) ∧
      exprValue I P (Function.update env "x" x) (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))) =
        exprValue I P (Function.update env "x" x) rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.body := by
  simp only [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  have h0 : P.powDefined x (env "r") := by tauto
  have h1 : P.powDefined x (env "s") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s")) (env "p") := by tauto
  have hs : env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") = P.pow x (env "r") * (env "a" + env "b" * P.pow x (env "s" + -1 * env "r")) := by rw [e1]; ring
  rw [hs] at hv ⊢
  obtain ⟨f1, f2, f3⟩ := hM h0 h1 hv
  rw [mul_comm (env "r") (env "p")] at f1 f3
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "Fx" [x]) * f3

/-- For coefficients that are not negative and exponents between -1 and 1, off the cut of the powers of `x`. -/
def rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts : CalculusRule := { rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting with
  id := rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.ge (.var "a") (.int 0),
    .ge (.var "b") (.int 0),
    .ge (.var "r") (.int (-1)),
    .ge (.var "s") (.var "r"),
    .ge (.int 1) (.var "s"),
    .ge (.app2 .add (.var "r") (.int 1)) (.var "s")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.4.1 #31 for every exponent, for coefficients that are not negative and exponents of x between -1 and 1, off the cut of the powers of x" }

/-- The heads `rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts_holds_complex : rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_rewriting_of_conditions ⟨rfl, rfl, List.cons_ne_nil _ _⟩ ⟨rfl, rfl, by decide⟩
    (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.heads]) (fun E _ => branchCutsAreThin_x E _ _) fun E _ env hc x hF hx => ?_
  have L := InterpretationLaws.complexWithHeads E
  have hx : x ∈ Complex.slitPlane := by simpa [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting, exprValue] using hx
  simp [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] at hc
  obtain ⟨ka, kb, hr, ss1, ss2, ss3⟩ := hc
  replace ka : 0 ≤ (env "a").re ∧ (env "a").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge ka rfl
  replace kb : 0 ≤ (env "b").re ∧ (env "b").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge kb rfl
  obtain ⟨hr1, hr2⟩ := im_eq_and_re_le_of_ge hr (by simp)
  simp only [Complex.neg_re, Complex.one_re] at hr2
  have u0 := Complex.slitPlane_ne_zero hx
  obtain ⟨ts1, ts2⟩ := im_eq_and_re_le_of_ge ss1 hr1
  have ts3 := (im_eq_and_re_le_of_ge ss2 ts1).2
  have ts4 := (im_eq_and_re_le_of_ge ss3 ts1).2
  have zs : env "s" + -1 * env "r" = (((env "s").re - (env "r").re : ℝ) : ℂ) := Complex.ext (by simp [sub_eq_add_neg]) (by simp [ts1, hr1])
  simp only [Complex.one_re, Complex.add_re] at ts3 ts4
  have hD1 : 0 ≤ min 1 (1 - (env "r").re) := le_min zero_le_one (by linarith)
  have hD2 : min 1 (1 - (env "r").re) ≤ 1 := min_le_left _ _
  have hw := sector_width_lt hx hD1 hD2
  exact rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting_integrand_eq_of_moves L env x hF fun _ _ => powerMovesOut_complex_of_isInSector (D := min 1 (1 - (env "r").re)) (Complex.ext rfl hr1) hx hr2 hD1 hD2
    (by linarith [min_le_right 1 (1 - (env "r").re)]) ((isInSector_const _ ka).add hw (isInSector_term u0 kb zs (by linarith) (le_min (by linarith) (by linarith))))

/-- With `r = -1` and `p = 1/2`, `(x⁻¹ + 2)^(1/2)` is the integrand: it has a value for `x < -1/2`, and the new integrand has none for `x < 0`. -/
def rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 2 else if s = "r" then -1 else if s = "p" then 2⁻¹ else 0

/-- Over ℝ, at `a = 1`, `b = 2`, `r = -1`, `p = 1/2`, the others `0`, and `x = -1`: the integrand is `1`, the new one has no value. -/
theorem rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts_not_holds_real : ¬rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.heads .real := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts_real <| by
  refine not_holdsOffAllCutsWithHeads_nil_real_of_not_reductionAt (functionsOfArgument (fun _ _ => 1 : String → ℝ → ℝ)) rfl rfl rfl rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample (t := -1) ?_ ?_ fun h => ?_
  · norm_num [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < -2⁻¹ by norm_num)] with v hv
    have h0 : v ≠ 0 := by rintro rfl; norm_num at hv
    have h1 : 0 < v⁻¹ + 2 := by
      have h2 : -2 < v⁻¹ := by rw [lt_inv_of_neg (by norm_num) (hv.trans (by norm_num))]; convert hv using 1; norm_num
      linarith
    have hP : (PowerExtension.realWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℝ → ℝ))).pow = fun u p => u ^ p := rfl
    have hD : ∀ u p : ℝ, (PowerExtension.realWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℝ → ℝ))).powDefined u p ↔ 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
    have hu' : ∀ n l, (FieldInterpretation.real.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℝ → ℝ))).ext.fnDefined n l := fun _ _ => trivial
    have k0 : ∃ k : ℤ, (0 : ℝ) = k := ⟨0, by simp⟩
    have k1 : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by simp⟩
    simp [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hP, hD, hu', h0, Real.rpow_neg_one]
    tauto
  · have h1 := (h.1 _ (List.mem_singleton_self _)).self_of_nhds
    simp [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h1
    have h2 := h1.1.1
    rcases h2 with h2 | ⟨-, k, hk⟩
    · norm_num at h2
    · have h3 : (2 * k : ℝ) = -1 := by rw [← hk]; norm_num
      have h4 : 2 * k = -1 := by exact_mod_cast h3
      omega

/-- With `r = 4` and `p = 1/2`, `(y^4)^(1/2)` is the integrand. -/
def rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingSample : String → ℂ := fun s => if s = "a" then 1 else if s = "r" then 4 else if s = "s" then 2 else if s = "p" then 2⁻¹ else 0

/-- Over ℂ, at `a = 1`, `r = 4`, `s = 2`, `p = 1/2`, the others `0` and `x = 1 + 2 i`: the integrand is `3 - 4 i`, the new one `-3 + 4 i`. -/
theorem rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange_not_holds_complex : ¬rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  have hP : (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have hu : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).ext.fn n l = (fun _ _ => 1 : String → ℂ → ℂ) n l.sum := fun _ _ => rfl
  have hu' : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).ext.fnDefined n l := fun _ _ => trivial
  refine not_holdsOffAllCutsWithHeads_nil_complex_of_not_reductionAt (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ)) rfl rfl rfl rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingSample (t := 1 + 2 * Complex.I) ?_ ?_ ?_
  · have k1 : ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))) rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingSample (.int (.app2 .mul (.var "r") (.pow (.int 2) (.int (-1))))) :=
      conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hD]) 2 (by norm_num [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingSample, evalWithPowers, hP, Complex.cpow_neg_one])
    have k2 : ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))) rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingSample (.int (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.pow (.int 2) (.int (-1))))) :=
      conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hD]) 1 (by norm_num [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingSample, evalWithPowers, hP, Complex.cpow_neg_one])
    simp only [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange, List.forall_mem_cons]
    exact ⟨.inr (.inr (.inr (k1))), .inr (.inr (.inr (k2))), by simp⟩
  · filter_upwards [eventually_fourth_power_mem_slitPlane] with v h
    simp [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hD, hP, hu, hu', h.1, h.2]
    have i4 : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    have i2 : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    refine ⟨?_, ?_⟩ <;> tauto
  · refine not_reductionAt_of_value_ne (by decide) ?_
    have e : (2 : ℂ)⁻¹ * 4 = 2 := by norm_num
    simp [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingSample, evalWithPowers, evalArgumentsWithPowers, hP, hu, e]
    exact fourth_power_root_ne

/-- With `r = 1` and `p = 1/2`, the root of `y` is the integrand. -/
def rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample : String → ℂ := fun s => if s = "a" ∨ s = "r" then 1 else if s = "p" then 2⁻¹ else 0

/-- Over ℂ, at `a = r = 1`, `p = 1/2`, the others `0` and `x = i`: the integrand is a root of `i`, the new integrand is `1`. -/
theorem rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases_not_holds_complex : ¬rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  have hP : (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have hu : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).ext.fn n l = (fun _ _ => 1 : String → ℂ → ℂ) n l.sum := fun _ _ => rfl
  have hu' : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).ext.fnDefined n l := fun _ _ => trivial
  have ha : ∀ z, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).fn .abs z = (‖z‖ : ℂ) := fun _ => rfl
  have ha' : ∀ z, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).fnDefined .abs z := fun _ => trivial
  refine not_holdsOffAllCutsWithHeads_nil_complex_of_not_reductionAt (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ)) rfl rfl rfl rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample (t := Complex.I) ?_ ?_ ?_
  · simp [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, two_inv_ne_int]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff])] with v hv
    simp [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hD, hP, hu, hu', hv]
  · refine not_reductionAt_of_value_ne (by decide) ?_
    simp [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample, evalWithPowers, evalArgumentsWithPowers, hP, hu, ha]
    exact one_ne_root_I

/-- The rule under any conditions for which the power of `y` moves out of the power of the sum. -/
theorem rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting_holds_of_moves {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hM : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ y : 𝕜, P.powDefined y (env "r") → P.powDefined y (env "s") → P.powDefined y (env "t") →
      PowerMovesOut P y (env "r") (env "a" + env "b" * P.pow y (env "s" + -1 * env "r") + env "c" * P.pow y (env "t" + -1 * env "r")) (env "p")) :
    ReductionHoldsForAllExponents I P "x" cs rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.body rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.result rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hM := hM env hc
  simp only [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  have h0 : P.powDefined x (env "r") := by tauto
  have h1 : P.powDefined x (env "s") := by tauto
  have h2 : P.powDefined x (env "t") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  obtain ⟨d2, e2⟩ := L.pow_eq_pow_mul_pow_sub h0 h2
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t")) (env "p") := by tauto
  have hs : env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t") = P.pow x (env "r") * (env "a" + env "b" * P.pow x (env "s" + -1 * env "r") + env "c" * P.pow x (env "t" + -1 * env "r")) := by rw [e1, e2]; ring
  rw [hs] at hv ⊢
  obtain ⟨f1, f2, f3⟩ := hM _ h0 h1 h2 hv
  rw [mul_comm (env "r") (env "p")] at f1 f3
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "Fx" [x]) * f3

/-- Over ℝ for every exponent `p`, if the power of `x` that is taken out does not change its sign: one of the exponents is not an integer, or `r` and `p r` are even. -/
def rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange : CalculusRule := { rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting with
  id := rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.id ++ "WithoutSignChange"
  conditions := [.or (.nint (.var "r")) (.or (.nint (.var "s")) (.or (.nint (.var "t")) (.or (.int (.var "p")) (.int (.app2 .mul (.var "r") (.pow (.int 2) (.int (-1)))))))),
    .or (.nint (.var "r")) (.or (.nint (.var "s")) (.or (.nint (.var "t")) (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.pow (.int 2) (.int (-1))))))))]
  description := "Rubi 4.17.3.0 1.4.1 #32 for every exponent p for which the powers of x keep their sign" }

/-- The heads `rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange` uses, with their registered meanings. -/
def rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.heads : List HeadSemantics := []

theorem rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange_holds_real : rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting_holds_of_moves L ?_
  intro env hc y h0 h1 h2 hv
  simp only [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, true_and, and_true, Int.cast_ofNat, zpow_neg_one, Int.reduceNeg, Int.cast_neg, Int.cast_one] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hy : (∃ k : ℤ, env "p" = k) ∨ 0 < y ∨ (∃ j : ℤ, env "r" = 2 * j) ∧ ∃ j : ℤ, env "r" * env "p" = 2 * j := by
    rcases hc1 with h | h | h | h | ⟨-, j, hj⟩
    · exact .inr (.inl (pos_of_noninteger_power h0 h))
    · exact .inr (.inl (pos_of_noninteger_power h1 h))
    · exact .inr (.inl (pos_of_noninteger_power h2 h))
    · exact .inl h
    · rcases hc2 with h | h | h | h | ⟨-, k, hk⟩
      · exact .inr (.inl (pos_of_noninteger_power h0 h))
      · exact .inr (.inl (pos_of_noninteger_power h1 h))
      · exact .inr (.inl (pos_of_noninteger_power h2 h))
      · exact .inl h
      · exact .inr (.inr ⟨⟨j, by linear_combination 2 * hj⟩, k, by linear_combination 2 * hk⟩)
  exact powerMovesOut_real_values h0 hy hv

/-- For an exponent `p` that is not an integer, over ℝ: the powers of the absolute values, also where the base is negative. -/
def rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases : CalculusRule := { rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting with
  id := rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.id ++ "AbsoluteBases"
  conditions := [.nint (.var "p")]
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))))]
  description := "Rubi 4.17.3.0 1.4.1 #32 for an exponent p that is not an integer, with absolute values" }

/-- The heads `rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases` uses, with their registered meanings. -/
def rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases_holds_of_absolute_values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (ha : ∀ z, I.fnDefined .abs z)
    (hM : ∀ env : String → 𝕜, (¬∃ k : ℤ, env "p" = k) → ∀ y w : 𝕜, P.powDefined y (env "r") → P.powDefined (P.pow y (env "r") * w) (env "p") →
      P.powDefined (I.fn .abs y) (env "p" * env "r") ∧ P.powDefined (I.fn .abs w) (env "p") ∧
        P.pow (P.pow y (env "r") * w) (env "p") = P.pow (I.fn .abs y) (env "p" * env "r") * P.pow (I.fn .abs w) (env "p")) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.conditions rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.body rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.result rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have h0 : P.powDefined x (env "r") := by tauto
  have h1 : P.powDefined x (env "s") := by tauto
  have h2 : P.powDefined x (env "t") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  obtain ⟨d2, e2⟩ := L.pow_eq_pow_mul_pow_sub h0 h2
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t")) (env "p") := by tauto
  have hs : env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t") = P.pow x (env "r") * (env "a" + env "b" * P.pow x (env "s" + -1 * env "r") + env "c" * P.pow x (env "t" + -1 * env "r")) := by rw [e1, e2]; ring
  rw [hs] at hv ⊢
  obtain ⟨g1, g2, g3⟩ := hM env hc _ _ h0 hv
  have g4 := ha x
  have g5 := ha (env "a" + env "b" * P.pow x (env "s" + -1 * env "r") + env "c" * P.pow x (env "t" + -1 * env "r"))
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "Fx" [x]) * g3

theorem rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases_holds_real : rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.heads],
    fun E _ => rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases_holds_of_absolute_values (InterpretationLaws.realWithHeads E) (fun _ => trivial) fun env hc y w h1 h2 => ?_⟩
  obtain ⟨f1, f2, f3⟩ := real_pow_mul_eq_abs (p := env "p") h1 (pos_of_noninteger_power h2 hc)
  rw [mul_comm (env "r") (env "p")] at f3
  exact ⟨.inl f1, .inl f2, f3⟩

/-- The two integrands are equal at a point `x` where the power of `x` moves out. -/
theorem rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting_integrand_eq_of_moves {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → 𝕜) (x : 𝕜)
    (hF : TermIsDefined I P (Function.update env "x" x) rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.body)
    (hM : P.powDefined x (env "r") → P.powDefined x (env "s") → P.powDefined x (env "t") → PowerMovesOut P x (env "r") (env "a" + env "b" * P.pow x (env "s" + -1 * env "r") + env "c" * P.pow x (env "t" + -1 * env "r")) (env "p")) :
    TermIsDefined I P (Function.update env "x" x) (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))) ∧
      exprValue I P (Function.update env "x" x) (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))) =
        exprValue I P (Function.update env "x" x) rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.body := by
  simp only [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  have h0 : P.powDefined x (env "r") := by tauto
  have h1 : P.powDefined x (env "s") := by tauto
  have h2 : P.powDefined x (env "t") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  obtain ⟨d2, e2⟩ := L.pow_eq_pow_mul_pow_sub h0 h2
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t")) (env "p") := by tauto
  have hs : env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t") = P.pow x (env "r") * (env "a" + env "b" * P.pow x (env "s" + -1 * env "r") + env "c" * P.pow x (env "t" + -1 * env "r")) := by rw [e1, e2]; ring
  rw [hs] at hv ⊢
  obtain ⟨f1, f2, f3⟩ := hM h0 h1 h2 hv
  rw [mul_comm (env "r") (env "p")] at f1 f3
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "Fx" [x]) * f3

/-- For coefficients that are not negative and exponents between -1 and 1, off the cut of the powers of `x`. -/
def rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts : CalculusRule := { rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting with
  id := rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.ge (.var "a") (.int 0),
    .ge (.var "b") (.int 0),
    .ge (.var "c") (.int 0),
    .ge (.var "r") (.int (-1)),
    .ge (.var "s") (.var "r"),
    .ge (.int 1) (.var "s"),
    .ge (.app2 .add (.var "r") (.int 1)) (.var "s"),
    .ge (.var "t") (.var "r"),
    .ge (.int 1) (.var "t"),
    .ge (.app2 .add (.var "r") (.int 1)) (.var "t")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.4.1 #32 for every exponent, for coefficients that are not negative and exponents of x between -1 and 1, off the cut of the powers of x" }

/-- The heads `rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts_holds_complex : rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_rewriting_of_conditions ⟨rfl, rfl, List.cons_ne_nil _ _⟩ ⟨rfl, rfl, by decide⟩
    (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.heads]) (fun E _ => branchCutsAreThin_x E _ _) fun E _ env hc x hF hx => ?_
  have L := InterpretationLaws.complexWithHeads E
  have hx : x ∈ Complex.slitPlane := by simpa [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting, exprValue] using hx
  simp [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] at hc
  obtain ⟨ka, kb, kc, hr, ss1, ss2, ss3, st1, st2, st3⟩ := hc
  replace ka : 0 ≤ (env "a").re ∧ (env "a").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge ka rfl
  replace kb : 0 ≤ (env "b").re ∧ (env "b").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge kb rfl
  replace kc : 0 ≤ (env "c").re ∧ (env "c").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge kc rfl
  obtain ⟨hr1, hr2⟩ := im_eq_and_re_le_of_ge hr (by simp)
  simp only [Complex.neg_re, Complex.one_re] at hr2
  have u0 := Complex.slitPlane_ne_zero hx
  obtain ⟨ts1, ts2⟩ := im_eq_and_re_le_of_ge ss1 hr1
  have ts3 := (im_eq_and_re_le_of_ge ss2 ts1).2
  have ts4 := (im_eq_and_re_le_of_ge ss3 ts1).2
  have zs : env "s" + -1 * env "r" = (((env "s").re - (env "r").re : ℝ) : ℂ) := Complex.ext (by simp [sub_eq_add_neg]) (by simp [ts1, hr1])
  simp only [Complex.one_re, Complex.add_re] at ts3 ts4
  obtain ⟨tt1, tt2⟩ := im_eq_and_re_le_of_ge st1 hr1
  have tt3 := (im_eq_and_re_le_of_ge st2 tt1).2
  have tt4 := (im_eq_and_re_le_of_ge st3 tt1).2
  have zt : env "t" + -1 * env "r" = (((env "t").re - (env "r").re : ℝ) : ℂ) := Complex.ext (by simp [sub_eq_add_neg]) (by simp [tt1, hr1])
  simp only [Complex.one_re, Complex.add_re] at tt3 tt4
  have hD1 : 0 ≤ min 1 (1 - (env "r").re) := le_min zero_le_one (by linarith)
  have hD2 : min 1 (1 - (env "r").re) ≤ 1 := min_le_left _ _
  have hw := sector_width_lt hx hD1 hD2
  exact rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting_integrand_eq_of_moves L env x hF fun _ _ _ => powerMovesOut_complex_of_isInSector (D := min 1 (1 - (env "r").re)) (Complex.ext rfl hr1) hx hr2 hD1 hD2
    (by linarith [min_le_right 1 (1 - (env "r").re)]) (((isInSector_const _ ka).add hw (isInSector_term u0 kb zs (by linarith) (le_min (by linarith) (by linarith)))).add hw (isInSector_term u0 kc zt (by linarith) (le_min (by linarith) (by linarith))))

/-- With `r = -1` and `p = 1/2`, `(x⁻¹ + 2)^(1/2)` is the integrand: it has a value for `x < -1/2`, and the new integrand has none for `x < 0`. -/
def rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 2 else if s = "r" then -1 else if s = "p" then 2⁻¹ else 0

/-- Over ℝ, at `a = 1`, `b = 2`, `r = -1`, `p = 1/2`, the others `0`, and `x = -1`: the integrand is `1`, the new one has no value. -/
theorem rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts_not_holds_real : ¬rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.heads .real := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts_real <| by
  refine not_holdsOffAllCutsWithHeads_nil_real_of_not_reductionAt (functionsOfArgument (fun _ _ => 1 : String → ℝ → ℝ)) rfl rfl rfl rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample (t := -1) ?_ ?_ fun h => ?_
  · norm_num [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < -2⁻¹ by norm_num)] with v hv
    have h0 : v ≠ 0 := by rintro rfl; norm_num at hv
    have h1 : 0 < v⁻¹ + 2 := by
      have h2 : -2 < v⁻¹ := by rw [lt_inv_of_neg (by norm_num) (hv.trans (by norm_num))]; convert hv using 1; norm_num
      linarith
    have hP : (PowerExtension.realWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℝ → ℝ))).pow = fun u p => u ^ p := rfl
    have hD : ∀ u p : ℝ, (PowerExtension.realWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℝ → ℝ))).powDefined u p ↔ 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
    have hu' : ∀ n l, (FieldInterpretation.real.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℝ → ℝ))).ext.fnDefined n l := fun _ _ => trivial
    have k0 : ∃ k : ℤ, (0 : ℝ) = k := ⟨0, by simp⟩
    have k1 : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by simp⟩
    simp [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hP, hD, hu', h0, Real.rpow_neg_one]
    tauto
  · have h1 := (h.1 _ (List.mem_singleton_self _)).self_of_nhds
    simp [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h1
    have h2 := h1.1.1
    rcases h2 with h2 | ⟨-, k, hk⟩
    · norm_num at h2
    · have h3 : (2 * k : ℝ) = -1 := by rw [← hk]; norm_num
      have h4 : 2 * k = -1 := by exact_mod_cast h3
      omega

/-- With `r = 4` and `p = 1/2`, `(y^4)^(1/2)` is the integrand. -/
def rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingSample : String → ℂ := fun s => if s = "a" then 1 else if s = "r" then 4 else if s = "s" ∨ s = "t" then 2 else if s = "p" then 2⁻¹ else 0

/-- Over ℂ, at `a = 1`, `r = 4`, `s = t = 2`, `p = 1/2`, the others `0` and `x = 1 + 2 i`: the integrand is `3 - 4 i`, the new one `-3 + 4 i`. -/
theorem rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange_not_holds_complex : ¬rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  have hP : (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have hu : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).ext.fn n l = (fun _ _ => 1 : String → ℂ → ℂ) n l.sum := fun _ _ => rfl
  have hu' : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).ext.fnDefined n l := fun _ _ => trivial
  refine not_holdsOffAllCutsWithHeads_nil_complex_of_not_reductionAt (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ)) rfl rfl rfl rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingSample (t := 1 + 2 * Complex.I) ?_ ?_ ?_
  · have k1 : ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))) rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingSample (.int (.app2 .mul (.var "r") (.pow (.int 2) (.int (-1))))) :=
      conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hD]) 2 (by norm_num [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingSample, evalWithPowers, hP, Complex.cpow_neg_one])
    have k2 : ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))) rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingSample (.int (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.pow (.int 2) (.int (-1))))) :=
      conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hD]) 1 (by norm_num [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingSample, evalWithPowers, hP, Complex.cpow_neg_one])
    simp only [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange, List.forall_mem_cons]
    exact ⟨.inr (.inr (.inr (.inr (k1)))), .inr (.inr (.inr (.inr (k2)))), by simp⟩
  · filter_upwards [eventually_fourth_power_mem_slitPlane] with v h
    simp [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hD, hP, hu, hu', h.1, h.2]
    have i4 : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    have i2 : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    refine ⟨?_, ?_⟩ <;> tauto
  · refine not_reductionAt_of_value_ne (by decide) ?_
    have e : (2 : ℂ)⁻¹ * 4 = 2 := by norm_num
    simp [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingSample, evalWithPowers, evalArgumentsWithPowers, hP, hu, e]
    exact fourth_power_root_ne

/-- With `r = 1` and `p = 1/2`, the root of `y` is the integrand. -/
def rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample : String → ℂ := fun s => if s = "a" ∨ s = "r" then 1 else if s = "p" then 2⁻¹ else 0

/-- Over ℂ, at `a = r = 1`, `p = 1/2`, the others `0` and `x = i`: the integrand is a root of `i`, the new integrand is `1`. -/
theorem rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases_not_holds_complex : ¬rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  have hP : (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have hu : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).ext.fn n l = (fun _ _ => 1 : String → ℂ → ℂ) n l.sum := fun _ _ => rfl
  have hu' : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).ext.fnDefined n l := fun _ _ => trivial
  have ha : ∀ z, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).fn .abs z = (‖z‖ : ℂ) := fun _ => rfl
  have ha' : ∀ z, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).fnDefined .abs z := fun _ => trivial
  refine not_holdsOffAllCutsWithHeads_nil_complex_of_not_reductionAt (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ)) rfl rfl rfl rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample (t := Complex.I) ?_ ?_ ?_
  · simp [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, two_inv_ne_int]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff])] with v hv
    simp [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hD, hP, hu, hu', hv]
  · refine not_reductionAt_of_value_ne (by decide) ?_
    simp [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample, evalWithPowers, evalArgumentsWithPowers, hP, hu, ha]
    exact one_ne_root_I

/-- The rule under any conditions for which the power of `y` moves out of the power of the sum. -/
theorem rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting_holds_of_moves {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hM : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ y : 𝕜, P.powDefined y (env "r") → P.powDefined y (env "s") → P.powDefined y (env "t") → P.powDefined y (env "q") →
      PowerMovesOut P y (env "r") (env "a" + env "b" * P.pow y (env "s" + -1 * env "r") + env "c" * P.pow y (env "t" + -1 * env "r") + env "d" * P.pow y (env "q" + -1 * env "r")) (env "p")) :
    ReductionHoldsForAllExponents I P "x" cs rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.body rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.result rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hM := hM env hc
  simp only [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  have h0 : P.powDefined x (env "r") := by tauto
  have h1 : P.powDefined x (env "s") := by tauto
  have h2 : P.powDefined x (env "t") := by tauto
  have h3 : P.powDefined x (env "q") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  obtain ⟨d2, e2⟩ := L.pow_eq_pow_mul_pow_sub h0 h2
  obtain ⟨d3, e3⟩ := L.pow_eq_pow_mul_pow_sub h0 h3
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t") + env "d" * P.pow x (env "q")) (env "p") := by tauto
  have hs : env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t") + env "d" * P.pow x (env "q") = P.pow x (env "r") * (env "a" + env "b" * P.pow x (env "s" + -1 * env "r") + env "c" * P.pow x (env "t" + -1 * env "r") + env "d" * P.pow x (env "q" + -1 * env "r")) := by rw [e1, e2, e3]; ring
  rw [hs] at hv ⊢
  obtain ⟨f1, f2, f3⟩ := hM _ h0 h1 h2 h3 hv
  rw [mul_comm (env "r") (env "p")] at f1 f3
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "Fx" [x]) * f3

/-- Over ℝ for every exponent `p`, if the power of `x` that is taken out does not change its sign: one of the exponents is not an integer, or `r` and `p r` are even. -/
def rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange : CalculusRule := { rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting with
  id := rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.id ++ "WithoutSignChange"
  conditions := [.or (.nint (.var "r")) (.or (.nint (.var "s")) (.or (.nint (.var "t")) (.or (.nint (.var "q")) (.or (.int (.var "p")) (.int (.app2 .mul (.var "r") (.pow (.int 2) (.int (-1))))))))),
    .or (.nint (.var "r")) (.or (.nint (.var "s")) (.or (.nint (.var "t")) (.or (.nint (.var "q")) (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.pow (.int 2) (.int (-1)))))))))]
  description := "Rubi 4.17.3.0 1.4.1 #33 for every exponent p for which the powers of x keep their sign" }

/-- The heads `rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange` uses, with their registered meanings. -/
def rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.heads : List HeadSemantics := []

theorem rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange_holds_real : rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting_holds_of_moves L ?_
  intro env hc y h0 h1 h2 h3 hv
  simp only [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, true_and, and_true, Int.cast_ofNat, zpow_neg_one, Int.reduceNeg, Int.cast_neg, Int.cast_one] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hy : (∃ k : ℤ, env "p" = k) ∨ 0 < y ∨ (∃ j : ℤ, env "r" = 2 * j) ∧ ∃ j : ℤ, env "r" * env "p" = 2 * j := by
    rcases hc1 with h | h | h | h | h | ⟨-, j, hj⟩
    · exact .inr (.inl (pos_of_noninteger_power h0 h))
    · exact .inr (.inl (pos_of_noninteger_power h1 h))
    · exact .inr (.inl (pos_of_noninteger_power h2 h))
    · exact .inr (.inl (pos_of_noninteger_power h3 h))
    · exact .inl h
    · rcases hc2 with h | h | h | h | h | ⟨-, k, hk⟩
      · exact .inr (.inl (pos_of_noninteger_power h0 h))
      · exact .inr (.inl (pos_of_noninteger_power h1 h))
      · exact .inr (.inl (pos_of_noninteger_power h2 h))
      · exact .inr (.inl (pos_of_noninteger_power h3 h))
      · exact .inl h
      · exact .inr (.inr ⟨⟨j, by linear_combination 2 * hj⟩, k, by linear_combination 2 * hk⟩)
  exact powerMovesOut_real_values h0 hy hv

/-- For an exponent `p` that is not an integer, over ℝ: the powers of the absolute values, also where the base is negative. -/
def rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases : CalculusRule := { rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting with
  id := rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.id ++ "AbsoluteBases"
  conditions := [.nint (.var "p")]
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))))]
  description := "Rubi 4.17.3.0 1.4.1 #33 for an exponent p that is not an integer, with absolute values" }

/-- The heads `rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases` uses, with their registered meanings. -/
def rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases_holds_of_absolute_values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (ha : ∀ z, I.fnDefined .abs z)
    (hM : ∀ env : String → 𝕜, (¬∃ k : ℤ, env "p" = k) → ∀ y w : 𝕜, P.powDefined y (env "r") → P.powDefined (P.pow y (env "r") * w) (env "p") →
      P.powDefined (I.fn .abs y) (env "p" * env "r") ∧ P.powDefined (I.fn .abs w) (env "p") ∧
        P.pow (P.pow y (env "r") * w) (env "p") = P.pow (I.fn .abs y) (env "p" * env "r") * P.pow (I.fn .abs w) (env "p")) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.conditions rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.body rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.result rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have h0 : P.powDefined x (env "r") := by tauto
  have h1 : P.powDefined x (env "s") := by tauto
  have h2 : P.powDefined x (env "t") := by tauto
  have h3 : P.powDefined x (env "q") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  obtain ⟨d2, e2⟩ := L.pow_eq_pow_mul_pow_sub h0 h2
  obtain ⟨d3, e3⟩ := L.pow_eq_pow_mul_pow_sub h0 h3
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t") + env "d" * P.pow x (env "q")) (env "p") := by tauto
  have hs : env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t") + env "d" * P.pow x (env "q") = P.pow x (env "r") * (env "a" + env "b" * P.pow x (env "s" + -1 * env "r") + env "c" * P.pow x (env "t" + -1 * env "r") + env "d" * P.pow x (env "q" + -1 * env "r")) := by rw [e1, e2, e3]; ring
  rw [hs] at hv ⊢
  obtain ⟨g1, g2, g3⟩ := hM env hc _ _ h0 hv
  have g4 := ha x
  have g5 := ha (env "a" + env "b" * P.pow x (env "s" + -1 * env "r") + env "c" * P.pow x (env "t" + -1 * env "r") + env "d" * P.pow x (env "q" + -1 * env "r"))
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "Fx" [x]) * g3

theorem rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases_holds_real : rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.heads],
    fun E _ => rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases_holds_of_absolute_values (InterpretationLaws.realWithHeads E) (fun _ => trivial) fun env hc y w h1 h2 => ?_⟩
  obtain ⟨f1, f2, f3⟩ := real_pow_mul_eq_abs (p := env "p") h1 (pos_of_noninteger_power h2 hc)
  rw [mul_comm (env "r") (env "p")] at f3
  exact ⟨.inl f1, .inl f2, f3⟩

/-- The two integrands are equal at a point `x` where the power of `x` moves out. -/
theorem rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting_integrand_eq_of_moves {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → 𝕜) (x : 𝕜)
    (hF : TermIsDefined I P (Function.update env "x" x) rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.body)
    (hM : P.powDefined x (env "r") → P.powDefined x (env "s") → P.powDefined x (env "t") → P.powDefined x (env "q") → PowerMovesOut P x (env "r") (env "a" + env "b" * P.pow x (env "s" + -1 * env "r") + env "c" * P.pow x (env "t" + -1 * env "r") + env "d" * P.pow x (env "q" + -1 * env "r")) (env "p")) :
    TermIsDefined I P (Function.update env "x" x) (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))) ∧
      exprValue I P (Function.update env "x" x) (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))) =
        exprValue I P (Function.update env "x" x) rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.body := by
  simp only [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  have h0 : P.powDefined x (env "r") := by tauto
  have h1 : P.powDefined x (env "s") := by tauto
  have h2 : P.powDefined x (env "t") := by tauto
  have h3 : P.powDefined x (env "q") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  obtain ⟨d2, e2⟩ := L.pow_eq_pow_mul_pow_sub h0 h2
  obtain ⟨d3, e3⟩ := L.pow_eq_pow_mul_pow_sub h0 h3
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t") + env "d" * P.pow x (env "q")) (env "p") := by tauto
  have hs : env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t") + env "d" * P.pow x (env "q") = P.pow x (env "r") * (env "a" + env "b" * P.pow x (env "s" + -1 * env "r") + env "c" * P.pow x (env "t" + -1 * env "r") + env "d" * P.pow x (env "q" + -1 * env "r")) := by rw [e1, e2, e3]; ring
  rw [hs] at hv ⊢
  obtain ⟨f1, f2, f3⟩ := hM h0 h1 h2 h3 hv
  rw [mul_comm (env "r") (env "p")] at f1 f3
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "Fx" [x]) * f3

/-- For coefficients that are not negative and exponents between -1 and 1, off the cut of the powers of `x`. -/
def rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts : CalculusRule := { rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting with
  id := rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.ge (.var "a") (.int 0),
    .ge (.var "b") (.int 0),
    .ge (.var "c") (.int 0),
    .ge (.var "d") (.int 0),
    .ge (.var "r") (.int (-1)),
    .ge (.var "s") (.var "r"),
    .ge (.int 1) (.var "s"),
    .ge (.app2 .add (.var "r") (.int 1)) (.var "s"),
    .ge (.var "t") (.var "r"),
    .ge (.int 1) (.var "t"),
    .ge (.app2 .add (.var "r") (.int 1)) (.var "t"),
    .ge (.var "q") (.var "r"),
    .ge (.int 1) (.var "q"),
    .ge (.app2 .add (.var "r") (.int 1)) (.var "q")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.4.1 #33 for every exponent, for coefficients that are not negative and exponents of x between -1 and 1, off the cut of the powers of x" }

/-- The heads `rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts_holds_complex : rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_rewriting_of_conditions ⟨rfl, rfl, List.cons_ne_nil _ _⟩ ⟨rfl, rfl, by decide⟩
    (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.heads]) (fun E _ => branchCutsAreThin_x E _ _) fun E _ env hc x hF hx => ?_
  have L := InterpretationLaws.complexWithHeads E
  have hx : x ∈ Complex.slitPlane := by simpa [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting, exprValue] using hx
  simp [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] at hc
  obtain ⟨ka, kb, kc, kd, hr, ss1, ss2, ss3, st1, st2, st3, sq1, sq2, sq3⟩ := hc
  replace ka : 0 ≤ (env "a").re ∧ (env "a").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge ka rfl
  replace kb : 0 ≤ (env "b").re ∧ (env "b").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge kb rfl
  replace kc : 0 ≤ (env "c").re ∧ (env "c").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge kc rfl
  replace kd : 0 ≤ (env "d").re ∧ (env "d").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge kd rfl
  obtain ⟨hr1, hr2⟩ := im_eq_and_re_le_of_ge hr (by simp)
  simp only [Complex.neg_re, Complex.one_re] at hr2
  have u0 := Complex.slitPlane_ne_zero hx
  obtain ⟨ts1, ts2⟩ := im_eq_and_re_le_of_ge ss1 hr1
  have ts3 := (im_eq_and_re_le_of_ge ss2 ts1).2
  have ts4 := (im_eq_and_re_le_of_ge ss3 ts1).2
  have zs : env "s" + -1 * env "r" = (((env "s").re - (env "r").re : ℝ) : ℂ) := Complex.ext (by simp [sub_eq_add_neg]) (by simp [ts1, hr1])
  simp only [Complex.one_re, Complex.add_re] at ts3 ts4
  obtain ⟨tt1, tt2⟩ := im_eq_and_re_le_of_ge st1 hr1
  have tt3 := (im_eq_and_re_le_of_ge st2 tt1).2
  have tt4 := (im_eq_and_re_le_of_ge st3 tt1).2
  have zt : env "t" + -1 * env "r" = (((env "t").re - (env "r").re : ℝ) : ℂ) := Complex.ext (by simp [sub_eq_add_neg]) (by simp [tt1, hr1])
  simp only [Complex.one_re, Complex.add_re] at tt3 tt4
  obtain ⟨tq1, tq2⟩ := im_eq_and_re_le_of_ge sq1 hr1
  have tq3 := (im_eq_and_re_le_of_ge sq2 tq1).2
  have tq4 := (im_eq_and_re_le_of_ge sq3 tq1).2
  have zq : env "q" + -1 * env "r" = (((env "q").re - (env "r").re : ℝ) : ℂ) := Complex.ext (by simp [sub_eq_add_neg]) (by simp [tq1, hr1])
  simp only [Complex.one_re, Complex.add_re] at tq3 tq4
  have hD1 : 0 ≤ min 1 (1 - (env "r").re) := le_min zero_le_one (by linarith)
  have hD2 : min 1 (1 - (env "r").re) ≤ 1 := min_le_left _ _
  have hw := sector_width_lt hx hD1 hD2
  exact rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting_integrand_eq_of_moves L env x hF fun _ _ _ _ => powerMovesOut_complex_of_isInSector (D := min 1 (1 - (env "r").re)) (Complex.ext rfl hr1) hx hr2 hD1 hD2
    (by linarith [min_le_right 1 (1 - (env "r").re)]) ((((isInSector_const _ ka).add hw (isInSector_term u0 kb zs (by linarith) (le_min (by linarith) (by linarith)))).add hw (isInSector_term u0 kc zt (by linarith) (le_min (by linarith) (by linarith)))).add hw (isInSector_term u0 kd zq (by linarith) (le_min (by linarith) (by linarith))))

/-- With `r = -1` and `p = 1/2`, `(x⁻¹ + 2)^(1/2)` is the integrand: it has a value for `x < -1/2`, and the new integrand has none for `x < 0`. -/
def rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 2 else if s = "r" then -1 else if s = "p" then 2⁻¹ else 0

/-- Over ℝ, at `a = 1`, `b = 2`, `r = -1`, `p = 1/2`, the others `0`, and `x = -1`: the integrand is `1`, the new one has no value. -/
theorem rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts_not_holds_real : ¬rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts.heads .real := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts_real <| by
  refine not_holdsOffAllCutsWithHeads_nil_real_of_not_reductionAt (functionsOfArgument (fun _ _ => 1 : String → ℝ → ℝ)) rfl rfl rfl rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample (t := -1) ?_ ?_ fun h => ?_
  · norm_num [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < -2⁻¹ by norm_num)] with v hv
    have h0 : v ≠ 0 := by rintro rfl; norm_num at hv
    have h1 : 0 < v⁻¹ + 2 := by
      have h2 : -2 < v⁻¹ := by rw [lt_inv_of_neg (by norm_num) (hv.trans (by norm_num))]; convert hv using 1; norm_num
      linarith
    have hP : (PowerExtension.realWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℝ → ℝ))).pow = fun u p => u ^ p := rfl
    have hD : ∀ u p : ℝ, (PowerExtension.realWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℝ → ℝ))).powDefined u p ↔ 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
    have hu' : ∀ n l, (FieldInterpretation.real.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℝ → ℝ))).ext.fnDefined n l := fun _ _ => trivial
    have k0 : ∃ k : ℤ, (0 : ℝ) = k := ⟨0, by simp⟩
    have k1 : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by simp⟩
    simp [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hP, hD, hu', h0, Real.rpow_neg_one]
    tauto
  · have h1 := (h.1 _ (List.mem_singleton_self _)).self_of_nhds
    simp [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCuts, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAwayFromBranchCutsSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h1
    have h2 := h1.1.1
    rcases h2 with h2 | ⟨-, k, hk⟩
    · norm_num at h2
    · have h3 : (2 * k : ℝ) = -1 := by rw [← hk]; norm_num
      have h4 : 2 * k = -1 := by exact_mod_cast h3
      omega

/-- With `r = 4` and `p = 1/2`, `(y^4)^(1/2)` is the integrand. -/
def rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingSample : String → ℂ := fun s => if s = "a" then 1 else if s = "r" then 4 else if s = "s" ∨ s = "t" ∨ s = "q" then 2 else if s = "p" then 2⁻¹ else 0

/-- Over ℂ, at `a = 1`, `r = 4`, `s = t = q = 2`, `p = 1/2`, the others `0` and `x = 1 + 2 i`: the integrand is `3 - 4 i`, the new one `-3 + 4 i`. -/
theorem rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange_not_holds_complex : ¬rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  have hP : (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have hu : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).ext.fn n l = (fun _ _ => 1 : String → ℂ → ℂ) n l.sum := fun _ _ => rfl
  have hu' : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).ext.fnDefined n l := fun _ _ => trivial
  refine not_holdsOffAllCutsWithHeads_nil_complex_of_not_reductionAt (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ)) rfl rfl rfl rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingSample (t := 1 + 2 * Complex.I) ?_ ?_ ?_
  · have k1 : ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))) rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingSample (.int (.app2 .mul (.var "r") (.pow (.int 2) (.int (-1))))) :=
      conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hD]) 2 (by norm_num [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingSample, evalWithPowers, hP, Complex.cpow_neg_one])
    have k2 : ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))) rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingSample (.int (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.pow (.int 2) (.int (-1))))) :=
      conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hD]) 1 (by norm_num [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingSample, evalWithPowers, hP, Complex.cpow_neg_one])
    simp only [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange, List.forall_mem_cons]
    exact ⟨.inr (.inr (.inr (.inr (.inr (k1))))), .inr (.inr (.inr (.inr (.inr (k2))))), by simp⟩
  · filter_upwards [eventually_fourth_power_mem_slitPlane] with v h
    simp [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hD, hP, hu, hu', h.1, h.2]
    have i4 : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    have i2 : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    refine ⟨?_, ?_⟩ <;> tauto
  · refine not_reductionAt_of_value_ne (by decide) ?_
    have e : (2 : ℂ)⁻¹ * 4 = 2 := by norm_num
    simp [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingWithoutSignChange, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingSample, evalWithPowers, evalArgumentsWithPowers, hP, hu, e]
    exact fourth_power_root_ne

/-- With `r = 1` and `p = 1/2`, the root of `y` is the integrand. -/
def rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample : String → ℂ := fun s => if s = "a" ∨ s = "r" then 1 else if s = "p" then 2⁻¹ else 0

/-- Over ℂ, at `a = r = 1`, `p = 1/2`, the others `0` and `x = i`: the integrand is a root of `i`, the new integrand is `1`. -/
theorem rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases_not_holds_complex : ¬rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  have hP : (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have hu : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).ext.fn n l = (fun _ _ => 1 : String → ℂ → ℂ) n l.sum := fun _ _ => rfl
  have hu' : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).ext.fnDefined n l := fun _ _ => trivial
  have ha : ∀ z, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).fn .abs z = (‖z‖ : ℂ) := fun _ => rfl
  have ha' : ∀ z, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ))).fnDefined .abs z := fun _ => trivial
  refine not_holdsOffAllCutsWithHeads_nil_complex_of_not_reductionAt (functionsOfArgument (fun _ _ => 1 : String → ℂ → ℂ)) rfl rfl rfl rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample (t := Complex.I) ?_ ?_ ?_
  · simp [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, two_inv_ne_int]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff])] with v hv
    simp [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hD, hP, hu, hu', hv]
  · refine not_reductionAt_of_value_ne (by decide) ?_
    simp [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBases, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewritingAbsoluteBasesSample, evalWithPowers, evalArgumentsWithPowers, hP, hu, ha]
    exact one_ne_root_I

end OSR.Rubi
