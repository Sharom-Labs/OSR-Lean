module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_09.StatedRules009To026
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.WithExt
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Cosine substitution for a sine-weighted tangent trinomial

The shifted sine factor supplies the Jacobian; the common cosine power
clears the two tangent denominators when the combined order is even.
-/

namespace OSR.Rubi

/-! Substitutions whose integrand is a monomial in two functions -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Raising a quotient by an even integer monomial to a real power. The
written power of the signed base must have the matching even order. -/
private theorem pow_last_real {E : HeadInterpretation ℝ} {A B : String → ℝ} {N : MonomialBases ℝ}
    {f g : Expr} {l : String} {j z : ℤ}
    (h : MonomialQuotientValue _ (PowerExtension.realWithHeads E) A B N 0 0 0 j f g)
    (hl : B l = A l) (hj : Even j) (hz : Even z) (he : (j : ℝ) * A l = (z : ℝ)) :
    MonomialQuotientValue _ (PowerExtension.realWithHeads E) A B N 0 0 0 z (.pow f (.var l)) (.pow g (.var l)) := by
  intro hd
  obtain ⟨hg, hv⟩ := h hd.1
  have hjpos : 0 < N.t ^ j := by
    obtain ⟨k, rfl⟩ := hj
    rw [← two_mul, zpow_mul]
    exact zpow_pos (by simpa using sq_pos_of_ne_zero N.t_ne) _
  simp [MonomialBases.monomial] at hv
  have hp : RealPowerIsDefined (evalWithPowers _ (PowerExtension.realWithHeads E) A f) (A l) :=
    (pow_defined_iff_real _ _ _).1 (hd.2.2.resolve_left (by simp [Expr.closed]))
  rw [hv, mul_comm] at hp
  obtain ⟨hD, hpv⟩ := hp.const_mul (.inr hjpos)
  have hpow : (N.t ^ j) ^ (A l) = N.t ^ z := by
    by_cases ht : 0 < N.t
    · rw [← Real.rpow_intCast, ← Real.rpow_mul ht.le, he, Real.rpow_intCast]
    · have hn : N.t < 0 := lt_of_le_of_ne (le_of_not_gt ht) N.t_ne
      rw [← Real.rpow_intCast, RealPowerIsDefined.rpow_even_of_neg_base hn hj,
        ← Real.rpow_mul (neg_pos.mpr hn).le, he, ← RealPowerIsDefined.rpow_even_of_neg_base hn hz,
        Real.rpow_intCast]
  refine ⟨⟨hg, trivial, .inr ((pow_defined_iff_real _ _ _).2 (by simpa only [evalWithPowers, hl] using hD))⟩, ?_⟩
  simp only [evalWithPowers, realWithHeads_pow, hl, MonomialBases.monomial, zpow_zero, one_mul]
  rw [hv, mul_comm (evalWithPowers _ _ B g), hpv, hpow, mul_comm]

/-- Keep the powers needed by this chart and the actual slope and scale divisors. -/
def rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder : CalculusRule := { rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitution with
  id := "integration.rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:27"
  conditions := [.ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.var "p")),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder.heads : List HeadSemantics := []

private theorem rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder_holds_with_heads (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents _ (PowerExtension.realWithHeads E) rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder.x rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder.conditions rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder.body rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder.result
      rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder.integrals rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder.substs := by
  let K := PowerDerivativeLaws.realWithHeads E
  let A := TrigAndExpLaws.realWithHeads E
  refine substitutionHoldsForAllExponents_of_trig_pair
    (φ := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (by decide) (.cos A) fun env hc => ?_
  have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
  obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 3) rfl))
  obtain ⟨_, jp, hp⟩ := hc _ (List.mem_of_getElem? (i := 4) rfl)
  have hp' : env "n" * env "p" = (jp : ℝ) := by
    exact (intValue?_eq_some_iff _ _).1 hp
  have hpp : (env "n" * env "p") * 2 = ((2 * jp : ℤ) : ℝ) := by rw [hp']; push_cast; ring
  obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
  have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
    decide, by decide⟩ ⟨by decide, by decide⟩
  have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
    decide⟩ h0e hδ s (.mul (.mul (.int (-1)) s) (.inv K (.var (m := "e") (by decide) (by decide))
    h0e))
  refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
  set u := env "d" + env "e" * v
  have hcos : (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
  have hsin : (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
  refine ⟨trivial, hsin, evalWithPowers _ (PowerExtension.realWithHeads E) env (.fn "g" (.args [.var "d", .var "e"])), 1, (FieldInterpretation.real.withHeadInterpretation E).cos u, hδ,
    one_ne_zero, hcos, rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
  · rw [ha, hb]; push_cast; field_simp
  have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers _ (PowerExtension.realWithHeads E) env (.fn "g" (.args [.var "d", .var "e"])))⁻¹ * (FieldInterpretation.real.withHeadInterpretation E).cos u)
    ((FieldInterpretation.real.withHeadInterpretation E).cos u) (by field_simp)
  have fs : (FieldInterpretation.real.withHeadInterpretation E).cos u = N.monomial 0 0 0 1 := by simp [MonomialBases.monomial, hb, ht]
  have hq := (TrigPair.cos (P := PowerExtension.realWithHeads E) A).square u trivial
  rw [← hc'] at hq
  have q1 : 1 - (FieldInterpretation.real.withHeadInterpretation E).cos u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
        simp only [zpow_ofNat]
        ring)
    hq
  have vsin : evalWithPowers _ (PowerExtension.realWithHeads E) (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "d") (.app2
    .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg (FieldInterpretation.real.withHeadInterpretation E).sin hφ).trans (by simp [MonomialBases.monomial,
    hc', mul_comm])
  have vtan : evalWithPowers _ (PowerExtension.realWithHeads E) (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2
    .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 (-1) := (congrArg (FieldInterpretation.real.withHeadInterpretation E).tan hφ).trans (by
        rw [A.tan_eq]
        simp [MonomialBases.monomial, hc', ht])
  have hneg_order : ((-(2 * (2 * jn)) : ℤ) : ℝ) * env "p" = ((-(2 * jp) : ℤ) : ℝ) := by
    push_cast
    rw [← hp', hn]
    push_cast
    ring
  exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vsin hm (pow_last_real (l := "p") (j := -(2 * (2 * jn))) (z := -(2 * jp)) (.congr (.add (.add
    (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.scaled S fs) (.mul (.lit 2) (S.hasIntegerValue_variable (m :=
    "n") hn (by decide))))) (.div_factor_right (.div_factor_right (.mul_power_right (m := "n") K vtan hn (.of_equalValues (S.var
    (by decide)))) (.pow K (.scaled S fs) (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (.pow K
    (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide))
    (jn) (by ring)))) (by ring) (by ring) (by ring) (by ring)) (.div_factor_right (.mul_power_right (m := "n2") K
    vtan hn2 (.of_equalValues (S.var (by decide)))) (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1)
    (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (by ring) (by ring) (by ring) (by ring)) (by ring) (by ring) (by ring) (by ring)) (S.off "p" (by decide)) (by use -(2 * jn); ring) (by use -jp; ring) (by exact hneg_order))) (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable
    (m := "m") hm (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.pow K
    (.scaled S fs) (show HasIntegerValue _ _ _ _ (2 * jp) from ⟨⟨⟨trivial, trivial⟩, trivial⟩, by
      simp only [evalWithPowers, Function.update_of_ne (by decide : "n" ≠ "x"),
        Function.update_of_ne (by decide : "p" ≠ "x"), Int.cast_ofNat]
      change 2 * env "n" * env "p" = ((2 * jp : ℤ) : ℝ)
      linear_combination hpp⟩)) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder.heads rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder.heads], fun E _ =>
    rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder_holds_with_heads E⟩

/-- A negative cosine admits exactly the even orders for a positive real clearing factor. -/
theorem Section04_03_09.positive_clearing_factor_iff {t p : ℝ} (ht : t < 0) :
    (RealPowerIsDefined t (2*p) ∧ 0 < t^(2*p)) ↔ ∃ k : ℤ, p = k := by
  constructor
  · rintro ⟨hd, hp⟩
    obtain ⟨k, hk⟩ := hd.exists_int_of_not_pos ht.not_gt
    have he : Even k := by
      by_contra h
      rw [hk, RealPowerIsDefined.rpow_odd_of_neg_base ht (Int.not_even_iff_odd.1 h)] at hp
      linarith [Real.rpow_pos_of_pos (neg_pos.mpr ht) (k : ℝ)]
    obtain ⟨j, rfl⟩ := he
    exact ⟨j, by push_cast at hk; linarith⟩
  · rintro ⟨k, rfl⟩
    have hk : (2 : ℝ) * (k : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; rfl
    rw [hk]
    refine ⟨.inr ⟨ht.ne, _, rfl⟩, ?_⟩
    rw [Real.rpow_intCast, zpow_mul]
    exact zpow_pos (by simpa using sq_pos_of_ne_zero ht.ne) _

/-- At n=4 and p=1/2 the combined integer test admits a nonintegral outer order. -/
private theorem cosine_even_clearing_instance :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then Real.pi/4
      else if v = "n" then 4 else if v = "n2" then 8 else if v = "m" then 3 else if v = "p" then 1/2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have hc := Real.cos_pos_of_mem_Ioo (x := Real.pi / 4) (by constructor <;> linarith [Real.pi_pos])
  have hs : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  norm_num [rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitutionWithEvenClearingOrder,
    rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    pow_defined_iff_real, realWithHeads_pow, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    RealPowerIsDefined, Real.tan_pi_div_four, hc.ne', hs, Real.rpow_neg_one, intValue?_eq_some_iff]

end

end OSR.Rubi
