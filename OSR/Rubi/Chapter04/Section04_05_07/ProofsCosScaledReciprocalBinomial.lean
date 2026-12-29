module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.StatedRules005To031
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralScaledReciprocalBinomial

@[expose] public section
noncomputable section

/-! # The scaled cos binomial rewrite uses the reciprocal power on its source -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At integral outer order the scale is extracted at order `n*p`, not `n`. -/
def rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtDefinedReciprocalOrder : CalculusRule := { rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting with
  id := "integration.rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtDefinedReciprocalOrder"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:9"
  conditions := [.int (.var "p"),
    .or (.int (.app2 .mul (.var "n") (.var "p"))) (.gt (.var "d") (.int 0))] }

private theorem rewrite_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (J : PowerIdentities I P) (Z : PositiveFactor I P) :
    let r := rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtDefinedReciprocalOrder
    ReductionHoldsForAllExponents I P r.x r.conditions r.body r.result r.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hp := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2 hc.1
  have hsc := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2 hc.2.1
  have hs : (∃ k : ℤ, env "n" * env "p" = k) ∨ I.lt 0 (env "d") := by
    exact hsc.imp (fun h => h.2.imp fun _ h => (I.toInt?_eq _ _).1 h) (fun h => by simpa [evalWithPowers] using h.2.2)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, env "p" = k := hp.2.imp fun _ h => (I.toInt?_eq _ _).1 h
  simp only [rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtDefinedReciprocalOrder, rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, one_mul, neg_mul,
    List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, hk] at hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hm, ⟨hsec, hn⟩, hp⟩ := hF
  rw [L.fn.sec_eq] at hn hp ⊢
  obtain ⟨hv, hd, he, hnv, hnz, hval⟩ := scaled_reciprocal_binomial L J Z k hm hn
    (L.pow.ne_zero _ _ hp) (hk ▸ hs)
  exact ⟨⟨he, hnv, L.pow.int_defined _ _ hnz⟩, hd, by simpa [L.pow.pow_int] using hval⟩

theorem rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtDefinedReciprocalOrder_holds_complex : rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtDefinedReciprocalOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rewrite_holds InterpretationLaws.complex
    (PowerIdentities.complexWithHeads .none) (PositiveFactor.complexWithHeads .none)

/-- At the checked phase both the inner order and the extracted order are one half. -/
private theorem checked_instance :
    let r := rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtDefinedReciprocalOrder
    let env : String → ℂ := fun s => if s = "n" then 1 / 2 else if s = "m" then 1 / 2 else if s = "a" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" 0) r.body := by
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have hc' : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  have hu : (Complex.cos 1)⁻¹ ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, ← Complex.ofReal_inv, Complex.ofReal_mem_slitPlane]
    exact inv_pos.2 hc
  norm_num [rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtDefinedReciprocalOrder, rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, ComplexFunctions.sec, Complex.slitPlane_ne_zero hc',
    hc', hu, Complex.cpow_ne_zero_iff]
  exact Or.inr ⟨1, by norm_num⟩

end OSR.Rubi
