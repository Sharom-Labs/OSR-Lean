module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedRules011To042
public import OSR.Toolkit.MonomialCarry
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PositiveFactor
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Carry the power of a rescaled trinomial through a positive tangent or cotangent Jacobian. -/
theorem carry_real_trinomial_through_positive_square {E : HeadInterpretation ℝ} {A B : String → ℝ}
    {N : MonomialBases ℝ} {srcWeight dstWeight srcPoly dstPoly den : Expr} {k : ℤ}
    (hweight : MonomialQuotientValue (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) A B N 0 1 0 0 srcWeight dstWeight)
    (hpoly : MonomialQuotientValue (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) A B N 0 0 (2 * k) 0 srcPoly dstPoly)
    (hden : MonomialFactor (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) B N 0 0 (-2) 0 den)
    (hn : B "n" = k) (hp : B "p" = A "p") :
    MonomialQuotientValue (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) A B N 0 1 (-2) 0
      (.app2 .mul srcWeight (.pow srcPoly (.var "p")))
      (.app2 .mul (.app2 .mul dstWeight (.pow dstPoly (.var "p")))
        (.pow (.pow den (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1))) (.int (-1)))) := by
  intro hd
  obtain ⟨dw, ew⟩ := hweight hd.1
  obtain ⟨dp, ep⟩ := hpoly hd.2.1
  obtain ⟨dd, ed⟩ := hden
  simp only [MonomialBases.monomial, zpow_zero, zpow_one, mul_one, one_mul] at ew ep ed
  let u := N.c ^ (-2 : ℤ)
  have hu : 0 < u := by
    dsimp [u]
    rw [show (-2 : ℤ) = -(2 : ℤ) by decide, zpow_neg, zpow_two]
    exact inv_pos.mpr (mul_self_pos.mpr N.c_ne)
  have hscale : N.c ^ (2 * k) = u ^ (-(k : ℝ)) := by
    rw [← Int.cast_neg, Real.rpow_intCast, show u = N.c ^ (-2 : ℤ) from rfl, ← zpow_mul]
    congr 1
    ring
  rw [hscale] at ep
  have hb : 0 < u ^ (-(k : ℝ)) := Real.rpow_pos_of_pos hu _
  have hdSrc := hd.2.2.2.resolve_left (by simp [Expr.closed])
  change 0 < evalWithPowers _ _ A srcPoly ∨ evalWithPowers _ _ A srcPoly ≠ 0 ∧ ∃ j : ℤ, A "p" = j at hdSrc
  rw [ep] at hdSrc
  let b := evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) B dstPoly
  have hdDst : 0 < b ∨ b ≠ 0 ∧ ∃ j : ℤ, A "p" = j := by
    rcases hdSrc with h | ⟨h, j, hj⟩
    · exact .inl (pos_of_mul_pos_left h hb.le)
    · exact .inr ⟨left_ne_zero_of_mul h, j, hj⟩
  let p := A "p"
  have hpow : (b * u ^ (-(k : ℝ))) ^ p = b ^ p * (u ^ (-(k : ℝ))) ^ p := by
    rcases hdDst with h | ⟨_, j, hj⟩
    · exact Real.mul_rpow h.le hb.le
    · have hpj : p = (j : ℝ) := hj
      simp only [hpj, Real.rpow_intCast, mul_zpow]
  have hcancel : (u ^ (-(k : ℝ))) ^ p = (u ^ ((k : ℝ) * p + 1))⁻¹ * u := by
    calc
      _ = u ^ (-(k : ℝ) * p) := (Real.rpow_mul hu.le ..).symm
      _ = u ^ (-((k : ℝ) * p + 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hu, Real.rpow_neg hu.le, Real.rpow_one]
  have hdenPos : 0 < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) B den := ed.symm ▸ hu
  refine ⟨⟨⟨dw, dp, trivial, .inr ?_⟩, ?_⟩, ?_⟩
  · -- The quotient and the positive Jacobian powers are all defined.
    change 0 < b ∨ b ≠ 0 ∧ ∃ j : ℤ, B "p" = j
    rwa [hp]
  · exact ⟨⟨dd, ⟨⟨trivial, trivial⟩, trivial⟩, .inr (.inl hdenPos)⟩, trivial,
      .inr (.inl (Real.rpow_pos_of_pos hdenPos _))⟩
  · simp only [evalWithPowers, MonomialBases.monomial, zpow_zero, zpow_one, mul_one, one_mul, Int.cast_one, Int.cast_neg]
    change _ * (_ ^ (A "p")) = (_ * (_ ^ (B "p")) * ((_ ^ (B "n" * B "p" + 1)) ^ (-1 : ℝ))) * (N.b * u)
    rw [ew, ep, hn, hp, ed, Real.rpow_neg_one, hpow, hcancel]
    ring

/-- The corrected tangent or cotangent substitution for arbitrary real trinomial order. -/
def rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder : CalculusRule := { rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected with
  id := "integration.rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:45"
  conditions := [.ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "e") (.int 0),
    .or (.int (.var "m")) (.gt (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0))] }

noncomputable def rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.heads : List HeadSemantics := []

theorem rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder_holds_of_laws (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    SubstitutionHoldsForAllExponents I P rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.x rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.conditions rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.body rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.result
      rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.integrals rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.substs := by
  dsimp only
  let K := PowerDerivativeLaws.realWithHeads E
  let A := TrigAndExpLaws.realWithHeads E
  let G := Toolkit.PowerAlgebraLaws.real_with_heads E
  let Z := PositiveFactor.realWithHeads E
  exact substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have hz := int_or_pos_of_conditionHolds (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (Z.constantValue_pow_succ K hz hδ s (by decide) (by decide)) (.inv K (.var (m := "e") (by
      decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨hcos, hcos, evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.fn "f" (.args [.var "d", .var "e"])), ((PowerExtension.realWithHeads E).pow (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env
      (.fn "f" (.args [.var "d", .var "e"]))) (env "m")), (FieldInterpretation.real.withHeadInterpretation E).tan u, hδ, (Z.pow_ne K G hz hδ),
      (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ * (FieldInterpretation.real.withHeadInterpretation E).tan u)
      ((FieldInterpretation.real.withHeadInterpretation E).tan u) (by field_simp)
    have hT : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.var "x")))) = (FieldInterpretation.real.withHeadInterpretation E).tan u := congrArg ((FieldInterpretation.real.withHeadInterpretation E).tan) hφ
    have fs : (FieldInterpretation.real.withHeadInterpretation E).tan u = N.monomial 0 0 0 1 := by simp [MonomialBases.monomial, hb, ht]
    have fx : Function.update env "x" ((evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ *
      (FieldInterpretation.real.withHeadInterpretation E).tan u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb,
      ht, mul_comm])
    have hq := (TrigPair.tan (P := (PowerExtension.realWithHeads E)) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + (FieldInterpretation.real.withHeadInterpretation E).tan u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 0 1 := (congrArg (FieldInterpretation.real.withHeadInterpretation E).tan hφ).trans (by simp [MonomialBases.monomial,
      hc', ht])
    have vsin : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg (FieldInterpretation.real.withHeadInterpretation E).sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact carry_real_trinomial_through_positive_square (k := 2 * jn)
      (MonomialQuotientValue.congr (PositiveFactor.mono Z K G hz S hT (by decide) hb) (by ring) (by ring) (by ring) (by ring))
      (MonomialQuotientValue.congr (.add_swap (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.add_square S K ⟨trivial,
      Int.cast_one⟩ q1) (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (.div_factor_right (.div_factor_right (.mul_power_right (m :=
      "n") K vsin hn (.of_equalValues (S.var (by decide)))) (.pow K (.scaled S fs) (S.hasIntegerValue_variable (m := "n") hn
      (by decide)))) (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.hasIntegerValue_variable (m :=
      "n") hn (by decide)) (jn) (by ring)))) (.div_factor_right (.mul_power_right (m := "n2") K vsin hn2 (.of_equalValues
      (S.var (by decide)))) (.pow K (.scaled S fs) (.mul (.lit 2) (S.hasIntegerValue_variable (m := "n") hn (by
      decide))))) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)) (by ring) (by ring) (by ring) (by ring))
      (.add_square S K ⟨trivial, Int.cast_one⟩ q1) ((S.off "n" (by decide)).trans hn) (S.off "p" (by decide))

theorem rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.heads rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.heads], fun E _ =>
    rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder_holds_of_laws E⟩

theorem rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder_instance_real :
    let r := rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "p" then 1 / 2 else if s ∈ (["a", "d", "e"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  norm_num [rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder, rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected,  ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.fn,
    FieldInterpretation.fnDefined, intValue?_eq_some_iff, hs.ne', hc.ne', Real.tan_eq_sin_div_cos,
    Real.cot_eq_cos_div_sin, div_pos hs hc, div_pos hc hs, hs, hc, Real.rpow_zero]

/-- The corrected tangent or cotangent substitution for arbitrary real trinomial order. -/
def rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder : CalculusRule := { rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected with
  id := "integration.rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:46"
  conditions := [.ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "e") (.int 0),
    .or (.int (.var "m")) (.gt (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0))] }

noncomputable def rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.heads : List HeadSemantics := []

theorem rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder_holds_of_laws (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    SubstitutionHoldsForAllExponents I P rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.x rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.conditions rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.body rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.result
      rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.integrals rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.substs := by
  dsimp only
  let K := PowerDerivativeLaws.realWithHeads E
  let A := TrigAndExpLaws.realWithHeads E
  let G := Toolkit.PowerAlgebraLaws.real_with_heads E
  let Z := PositiveFactor.realWithHeads E
  exact substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cot A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have hz := int_or_pos_of_conditionHolds (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (.mul (.int (-1)) (Z.constantValue_pow_succ K hz hδ s (by decide) (by decide))) (.inv K
      (.var (m := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "n" (by decide) hF
    have hsin : (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 := fr.sin_ne_zero_of_cot_occurs A (by decide) hF
    refine ⟨hsin, hsin, evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.fn "f" (.args [.var "d", .var "e"])), ((PowerExtension.realWithHeads E).pow (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env
      (.fn "f" (.args [.var "d", .var "e"]))) (env "m")), ((FieldInterpretation.real.withHeadInterpretation E).fn .cot) u, hδ, (Z.pow_ne K G hz hδ),
      (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_,
      ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ * ((FieldInterpretation.real.withHeadInterpretation E).fn .cot)
      u) (((FieldInterpretation.real.withHeadInterpretation E).fn .cot) u) (by field_simp)
    have hT : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.var "x")))) = ((FieldInterpretation.real.withHeadInterpretation E).fn .cot) u := congrArg (((FieldInterpretation.real.withHeadInterpretation E).fn .cot)) hφ
    have fs : ((FieldInterpretation.real.withHeadInterpretation E).fn .cot) u = N.monomial 0 0 0 1 := by simp [MonomialBases.monomial, hb, ht]
    have fx : Function.update env "x" ((evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ *
      ((FieldInterpretation.real.withHeadInterpretation E).fn .cot) u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.cot (P := (PowerExtension.realWithHeads E)) A).square u hsin
    rw [← hc'] at hq
    have q1 : 1 + ((FieldInterpretation.real.withHeadInterpretation E).fn .cot) u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vcot : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 0 1 := (congrArg ((FieldInterpretation.real.withHeadInterpretation E).fn .cot) hφ).trans (by simp
      [MonomialBases.monomial, hc', ht])
    have vcos : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg (FieldInterpretation.real.withHeadInterpretation E).cos hφ).trans (by
          rw [A.cos_eq_cot_mul_sin _ hsin]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact carry_real_trinomial_through_positive_square (k := 2 * jn)
      (MonomialQuotientValue.congr (PositiveFactor.mono Z K G hz S hT (by decide) hb) (by ring) (by ring) (by ring) (by ring))
      (MonomialQuotientValue.congr (.add_swap (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.add_square S K ⟨trivial,
      Int.cast_one⟩ q1) (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (.div_factor_right (.div_factor_right (.mul_power_right (m :=
      "n") K vcos hn (.of_equalValues (S.var (by decide)))) (.pow K (.scaled S fs) (S.hasIntegerValue_variable (m := "n") hn
      (by decide)))) (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.hasIntegerValue_variable (m :=
      "n") hn (by decide)) (jn) (by ring)))) (.div_factor_right (.mul_power_right (m := "n2") K vcos hn2 (.of_equalValues
      (S.var (by decide)))) (.pow K (.scaled S fs) (.mul (.lit 2) (S.hasIntegerValue_variable (m := "n") hn (by
      decide))))) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)) (by ring) (by ring) (by ring) (by ring))
      (.add_square S K ⟨trivial, Int.cast_one⟩ q1) ((S.off "n" (by decide)).trans hn) (S.off "p" (by decide))

theorem rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.heads rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.heads], fun E _ =>
    rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder_holds_of_laws E⟩

theorem rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder_instance_real :
    let r := rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "p" then 1 / 2 else if s ∈ (["a", "d", "e"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  norm_num [rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder, rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected,  ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.fn,
    FieldInterpretation.fnDefined, intValue?_eq_some_iff, hs.ne', hc.ne', Real.tan_eq_sin_div_cos,
    Real.cot_eq_cos_div_sin, div_pos hs hc, div_pos hc hs, hs, hc, Real.rpow_zero]

end OSR.Rubi
