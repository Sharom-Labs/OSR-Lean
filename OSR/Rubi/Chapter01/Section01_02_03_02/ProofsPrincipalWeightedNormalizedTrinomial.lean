module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_02_03_01.ProofsPrincipalNormalizedTrinomial
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsLocallyConstantFactor

@[expose] public section

/-! # Weighted normalized trinomial powers with a principal discriminant root -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local macro "read_normalized_trinomial" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp [rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting,
    CalculusRule.restrictedBody, CalculusRule.bodyOffCuts, ConditionHoldsWithPrincipalValues,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
    evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.variesWith, Expr.varList, Expr.closed,
    FieldInterpretation.withHeadInterpretation, Function.update, PrincipalDomain.complex,
    undefinedOnBranchCutsOf, undefinedAtZerosOf, PowerExtension.complexWithHeads, PowerExtension.complex,
    assignmentWithIntegralValues, Complex.cpow_natCast, Complex.cpow_neg, Complex.cpow_one, neg_one_mul,
    -eventually_and, -eventually_const, -mul_eq_zero, -Complex.cpow_eq_zero_iff] $[$loc]?)

set_option hygiene false in
local macro "normalized_factors" : tactic => `(tactic|
  (
   let s := FieldInterpretation.complex.root (env "b" ^ 2 + -(4 * env "a" * env "c")) 2
   let u : ℂ := 2 * env "c" * (env "b" + s)⁻¹
   let w : ℂ := 2 * env "c" * (env "b" + -s)⁻¹
   let A (v : ℂ) := 1 + 2 * env "c" * v ^ env "n" * (env "b" + s)⁻¹
   let B (v : ℂ) := 1 + 2 * env "c" * v ^ env "n" * (env "b" + -s)⁻¹
   have hsq : s ^ 2 = env "b" ^ 2 + -1 * 4 * env "a" * env "c" := by
     change ((env "b" ^ 2 + -(4 * env "a" * env "c")) ^ (2 : ℂ)⁻¹) ^ (2 : ℕ) = _
     rw [Complex.cpow_ofNat_inv_pow]; ring
   have hpoles := normalized_trinomial_factorization ha hcc hsq (0 : ℂ)))

set_option maxHeartbeats 500000 in
theorem rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting_holds_complex :
    rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting.HoldsForAllExponentsWithHeads
      rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting.heads .complex := by
  refine ⟨rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting_holds_off_all_cuts.1,
    fun E _ => ⟨?_, ⟨fun _ _ _ _ _ h => False.elim (List.not_mem_nil h), ?_⟩⟩⟩
  · intro _ env hc t hF
    have hC := hc
    simp only [rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hC
    read_normalized_trinomial at hC hF ⊢
    obtain ⟨_, _, hroot, ha, hcc, hn⟩ := hC
    normalized_factors
    have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hcc) (inv_ne_zero hpoles.1)
    have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hcc) (inv_ne_zero hpoles.2.1)
    have hx : ∀ᶠ v in 𝓝 t, PowerExtension.complex.powDefined v (env "n") := hF.mono fun _ h => h.2.1.1
    refine ((frequently_normalized_trinomial_factors_off_cuts hn hu hw hx).and_eventually hF.eventually_nhds).mono
      fun r hr => (hr.1.and hr.2).mono fun v hv => ?_
    have hA : A v ∈ Complex.slitPlane := by convert hv.1.1 using 2; dsimp [A, u]; ring
    have hB : B v ∈ Complex.slitPlane := by convert hv.1.2 using 2; dsimp [B, w]; ring
    exact ⟨⟨hv.2, ⟨hv.2.2.1.1, hroot, hpoles.2.1⟩, .inr (.inl hB)⟩,
      ⟨hv.2.2.1.1, hroot, hpoles.1⟩, .inr (.inl hA)⟩
  · intro env hc t hF
    have hC := hc
    simp only [rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hC
    read_normalized_trinomial at hC hF ⊢
    obtain ⟨⟨hk, j, hj⟩, hn, hroot, ha, hcc, _⟩ := hC
    have ej : E.fn "k" [env "p"] = (j : ℂ) := (intValue?_eq_some_iff _ _).1 hj
    normalized_factors
    rw [hn] at hF ⊢
    simp only [inverse_two_toInt_empty, inverse_two_ne_int, false_and, and_false, exists_false, or_false, false_or] at hF
    let Q (v : ℂ) := env "a" + env "b" * v ^ env "n" + env "c" * v ^ (2 * env "n")
    have L := PowerDerivativeLaws.complex
    have facts : ∀ᶠ v in 𝓝 t, PowerExtension.complex.powDefined v (env "n") ∧
        PowerExtension.complex.powDefined v (2 * env "n") ∧ PowerExtension.complex.powDefined (Q v) (env "p") ∧
        A v ∈ Complex.slitPlane ∧ B v ∈ Complex.slitPlane := hF.mono fun _ h =>
      ⟨h.1.1.2.1.1, h.1.1.2.1.2, h.1.1.2.2, h.2.2, h.1.2.2⟩
    have factor : ∀ᶠ v in 𝓝 t, Q v = env "a" * A v * B v := facts.mono fun v hv => by
      have hx := L.ne_zero _ _ hv.1
      dsimp only [Q, A, B]
      rw [two_mul, Complex.cpow_add _ _ hx, ← pow_two]
      exact (normalized_trinomial_factorization ha hcc hsq (v ^ env "n")).2.2
    refine ⟨(hF.and facts).mono (fun v ⟨hf, hv⟩ => ?_), ?_⟩
    · exact ⟨⟨hf.1.1.1, ⟨hv.1, hroot, hpoles.1⟩, .inl hv.2.2.2.1⟩,
        ⟨⟨hv.1, hroot, hpoles.2.1⟩, .inl hv.2.2.2.2⟩⟩
    · intro Φ hΦ
      refine ⟨(hF.and facts).mono (fun v ⟨hf, hv⟩ => ?_), ?_⟩
      · have hA : A v ^ (env "p" + -E.fn "k" [env "p"]) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
            (.inl (Complex.slitPlane_ne_zero hv.2.2.2.1))
        have hB : B v ^ (env "p" + -E.fn "k" [env "p"]) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
            (.inl (Complex.slitPlane_ne_zero hv.2.2.2.2))
        exact ⟨⟨⟨hk, ha⟩, ⟨hv.1, hv.2.1⟩, hk, (by rw [ej]; exact cpowDefined_add_neg_int hv.2.2.1 j)⟩,
          ⟨⟨⟨hv.1, hroot, hpoles.1⟩, hk, .inl hv.2.2.2.1⟩,
            ⟨⟨hv.1, hroot, hpoles.2.1⟩, hk, .inl hv.2.2.2.2⟩⟩, .inl (mul_ne_zero hA hB)⟩
      · have ht := facts.self_of_nhds
        have dh := L.deriv _ _ ht.1
        have dA := ((((dh.const_mul (2 * env "c")).mul_const (env "b" + s)⁻¹)).const_add 1)
        have dB := ((((dh.const_mul (2 * env "c")).mul_const (env "b" + -s)⁻¹)).const_add 1)
        have dQ := ((dA.const_mul (env "a")).fun_mul dB).congr_of_eventuallyEq factor
        have dW := normalized_trinomial_weight_hasDerivAt_zero j dQ dA dB factor
          (show PowerExtension.complex.powDefined (Q t) (env "p" - j) from cpowDefined_add_neg_int ht.2.2.1 j)
          (.inl ht.2.2.2.1) (.inl ht.2.2.2.2)
        simp only [ej, Complex.cpow_intCast, ← sub_eq_add_neg, ← mul_inv_rev]
        change HasDerivAt (Φ "I1") ((env "d" * t) ^ env "m" * A t ^ env "p" * B t ^ env "p") t at hΦ
        refine (dW.fun_mul hΦ).congr_deriv ?_
        rw [zero_mul, zero_add]
        have hh := normalized_trinomial_weight_mul (p := env "p") j factor.self_of_nhds (L.ne_zero _ _ ht.2.2.1)
        change (env "a" ^ j * Q t ^ (env "p" - j) * (A t ^ (env "p" - j) * B t ^ (env "p" - j))⁻¹) *
          ((env "d" * t) ^ env "m" * A t ^ env "p" * B t ^ env "p") =
          (env "d" * t) ^ env "m" * Q t ^ env "p"
        linear_combination (env "d" * t) ^ env "m" * hh

/-- With `a = c = x = 1` and `b = 0`, the discriminant is `-4`. -/
theorem rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting_instance :
    let r := rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting.heads ∧
      let env : String → ℂ := fun k => if k = "b" then 0 else if k = "n2" then 2 else 1
      (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) ∧
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex r.varyingVariables env r.body := by
  let E : HeadInterpretation ℂ := { FieldInterpretation.complex.ext with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting.heads :=
    fun _ h => False.elim (List.not_mem_nil h)
  refine ⟨E, hE, ?_⟩
  read_normalized_trinomial
  norm_num [E, Complex.slitPlane, intValue?_eq_some_iff]

end OSR.Rubi
