module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules018To019
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Mixed sine and cosine primitives on the written split domain

For integral `k` the signed powers transfer by integer shifts. For
other `k`, a positive scale and a nonintegral source exponent force
the trigonometric factor positive, so ordinary positive-base laws apply.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

private theorem real_written_trig_split (E : HeadInterpretation ℝ) {b T n k : ℝ}
    (hg : (∃ j : ℤ, k = j) ∨ (0 < b ∧ ¬ ∃ j : ℤ, n = j))
    (h : (PowerExtension.realWithHeads E).powDefined (b * T) n) :
    let P := PowerExtension.realWithHeads E
    let q := (n + -1) * 2⁻¹ + -k
    P.powDefined b (2 * k + 1) ∧ P.powDefined (b * T) (2 * q) ∧
      P.pow b (2 * k + 1) * P.pow (b * T) (2 * q) * (P.pow (T ^ 2) q)⁻¹ *
        P.pow (T ^ 2) ((n + -1) * 2⁻¹) * T = P.pow (b * T) n := by
  let P := PowerExtension.realWithHeads E
  let K := PowerDerivativeLaws.realWithHeads E
  have hn := K.ne_zero _ _ h
  have hb := left_ne_zero_of_mul hn
  have hT := right_ne_zero_of_mul hn
  dsimp only
  set q := (n + -1) * 2⁻¹ + -k with hq
  rcases hg with ⟨j, rfl⟩ | ⟨hb0, hni⟩
  · have en : 2 * q = n + ((-(2 * j + 1) : ℤ) : ℝ) := by rw [hq]; push_cast; ring
    have e1 := K.pow_eq_pow_mul_zpow j (pow_ne_zero 2 hT)
      (show (n + -1) * 2⁻¹ = q + j by rw [hq]; ring)
    have e2 := K.pow_eq_pow_mul_zpow (2 * j + 1) hn (show n = 2 * q + ↑(2 * j + 1 : ℤ) by rw [en]; push_cast; ring)
    have e3 : P.pow b (2 * j + 1) = b ^ (2 * j + 1) := by simpa using K.pow_int b (2 * j + 1)
    have hp : P.powDefined (T ^ 2) q := .inl (sq_pos_of_ne_zero hT)
    refine ⟨by simpa using K.int_defined b (2 * j + 1) hb, K.defined_of_eq_add_int _ h en, ?_⟩
    rw [e1, e2, e3, mul_zpow, zpow_add_one₀ hT, zpow_mul, zpow_ofNat]
    have hn := (PowerAlgebraLaws.real_with_heads E).ne_zero _ _ hp
    field_simp
  · have hbt := RealRule.pos_of_not_int hni h
    have ht := pos_of_mul_pos_right hbt hb0.le
    refine ⟨.inl hb0, .inl hbt, ?_⟩
    change b ^ (2 * k + 1) * (b * T) ^ (2 * q) * ((T ^ 2) ^ q)⁻¹ *
      (T ^ 2) ^ ((n + -1) * 2⁻¹) * T = (b * T) ^ n
    rw [Real.mul_rpow hb0.le ht.le, ← Real.rpow_natCast_mul ht.le, ← Real.rpow_natCast_mul ht.le]
    have eb : 2 * k + 1 + 2 * q = n := by rw [hq]; ring
    have et : 2 * ((n + -1) * 2⁻¹) + 1 = n := by ring
    calc
      _ = (b ^ (2 * k + 1) * b ^ (2 * q)) * (T ^ (2 * q) * (T ^ (2 * q))⁻¹) *
          (T ^ (2 * ((n + -1) * 2⁻¹)) * T) := by push_cast; ring
      _ = b ^ n * T ^ n := by
        rw [← Real.rpow_add hb0, eb, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht _).ne', mul_one,
          ← Real.rpow_add_one ht.ne', et]
      _ = (b * T) ^ n := (Real.mul_rpow hb0.le ht.le).symm

/-- Keep the affine slope and head domain, with the exact guard for the written power split. -/
def rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateOnWrittenSplitDomain : CalculusRule :=
  { rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate with
    id := "integration.rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateOnWrittenSplitDomain"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:12"
    conditions := [.defined (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])),
    .or (.int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.gt (.var "b") (.int 0)),
    .or (.int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.nint (.var "n")),
    .ne (.var "f") (.int 0),
    .or (.nint (.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1))))) (.gt (.var "m") (.int (-1)))] }

noncomputable def rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateOnWrittenSplitDomain.heads : List HeadSemantics := rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate.heads

theorem rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateOnWrittenSplitDomain_holds_real :
    rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateOnWrittenSplitDomain.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateOnWrittenSplitDomain.heads .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have K := PowerDerivativeLaws.realWithHeads E
  have A := PowerAlgebraLaws.real_with_heads E
  have C := TrigAndExpLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateOnWrittenSplitDomain.heads, rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate.heads, rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm.heads]) hE
  simp [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateOnWrittenSplitDomain, rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, H.head, H.dom, FieldInterpretation.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  generalize I.ext.fn "k" [(n + -1) * 2⁻¹] = k at *
  obtain ⟨hk, h1, h2, hf, hm⟩ := hcs
  have hg : (∃ j : ℤ, k = j) ∨ (0 < b ∧ ¬ ∃ j : ℤ, n = j) := by
    rcases h1 with ⟨-, h⟩ | h
    · exact .inl h
    · rcases h2 with ⟨-, h'⟩ | h'
      · exact .inl h'
      · exact .inr ⟨h, fun ⟨j, hj⟩ => h' j hj⟩
  have hB : ¬IsNonpositiveInteger ((1 + m) * 2⁻¹) := hm.elim
    (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) (fun hm =>
      not_isNonpositiveInteger_iff.2 fun j hj => by
        have h1 : -1 < m := hm
        have h2 : (0 : ℝ) ≤ j := j.cast_nonneg
        linarith)
  have hm1 : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [add_comm, h]; simp⟩
  set q := (n + -1) * 2⁻¹ + -k with hq
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have hb : b ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ p2)
  have ha : a ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ p1)
  have ne2 : ∀ v, P.powDefined (b * I.sin (e + f * v)) n → I.sin (e + f * v) ≠ 0 := fun v hv =>
    right_ne_zero_of_mul (K.ne_zero _ _ hv)
  have c0 := ne2 t p2
  have split := fun v (hv : P.powDefined (b * I.sin (e + f * v)) n) => real_written_trig_split E hg hv
  have hGuard : ∀ᶠ v in 𝓝 t, (∀ p, P.powDefined (I.sin (e + f * v) ^ 2) p) ∧
      I.cos (e + f * v) ^ 2 < 1 := hF2.mono fun v hv => by
    have hp := sq_pos_of_ne_zero (ne2 v hv)
    exact ⟨fun _ => .inl hp, by linarith [C.sq (e + f * v)]⟩
  have hAt := hGuard.self_of_nhds
  have s0 : I.cos (e + f * t) ≠ 0 := right_ne_zero_of_mul (K.ne_zero _ _ p1)
  refine ⟨⟨⟨⟨⟨⟨hk, (split t p2).1⟩, hk,
    hF2.mono fun v hv => (split v hv).2.1⟩, hF1.mono fun v hv => K.defined_add_one hv⟩,
    ⟨hk, hGuard.mono fun _ hv => hv.1 _⟩,
    hGuard.mono fun _ hv => .inl ⟨⟨⟨ha, hf⟩, hm1⟩, A.ne_zero _ _ (hv.1 _)⟩⟩,
    hGuard.mono fun _ hv => .inr ⟨by ring, hB, .inl hv.2⟩⟩, ?_⟩
  have hl : HasDerivAt (fun v => e + f * v) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have ds : HasDerivAt (fun v => I.cos (e + f * v)) (-I.sin (e + f * t) * f) t := (C.cos _).comp t hl
  have dc : HasDerivAt (fun v => I.sin (e + f * v)) (I.cos (e + f * t) * f) t := (C.sin _).comp t hl
  have d1 := K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) (p := 2 * q)
    (split t p2).2.1 (dc.const_mul b)
  have d2 := K.hasDerivAt_comp_div (f := fun v => a * I.cos (e + f * v)) (p := m + 1)
    (K.defined_add_one p1) (ds.const_mul a)
  have d3 := K.hasDerivAt_comp_div (f := fun v => I.sin (e + f * v) ^ 2) (p := q) (hAt.1 _)
    (dc.fun_pow 2)
  have n3 := A.ne_zero _ _ (hAt.1 q)
  have h := (H.hasDerivAt_factor_mul_symm (a := (1 + -n) * 2⁻¹) (b := (1 + m) * 2⁻¹) (c := (3 + m) * 2⁻¹)
    (p := (n + -1) * 2⁻¹) (ρ := -(2 * f * I.sin (e + f * t) * (I.cos (e + f * t))⁻¹))
    (y := fun v => P.pow (b * I.sin (e + f * v)) (2 * q) * P.pow (a * I.cos (e + f * v)) (m + 1) *
      (P.pow (I.sin (e + f * v) ^ 2) q)⁻¹) (z := fun v => I.cos (e + f * v) ^ 2) hB (by ring)
    (by ring) hAt.2 (((d1.fun_mul d2).fun_mul (d3.fun_inv n3)).congr_deriv (by
      dsimp only [P] at *
      field_simp
      ring)) ((ds.fun_pow 2).congr_deriv (by push_cast; field_simp))).const_mul
        (-(P.pow b (2 * k + 1) * ((m + 1)⁻¹ * (f⁻¹ * a⁻¹))))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  swap
  · have eqOrder : 2 * q = n + -1 + -2 * k := by rw [hq]; ring
    dsimp only
    rw [eqOrder]
    ring
  have e1 : 1 - I.cos (e + f * t) ^ 2 = I.sin (e + f * t) ^ 2 := by
    linear_combination -(C.sq (e + f * t))
  rw [e1, K.pow_add_one m (K.ne_zero _ _ p1)]
  have hs := (split t p2).2.2
  generalize I.sin (e + f * t) = T at *
  generalize I.cos (e + f * t) = U at *
  generalize P.pow (a * U) m = X
  change P.pow b (2 * k + 1) * P.pow (b * T) (2 * q) * (P.pow (T ^ 2) q)⁻¹ *
    P.pow (T ^ 2) ((n + -1) * 2⁻¹) * T = P.pow (b * T) n at hs
  -- Reassociate the differentiated factor so it uses the split identity.
  refine Eq.trans ?_ (congrArg (X * ·) hs)
  dsimp only [P] at *
  field_simp
  ring

/-- The same power split in the complementary trigonometric coordinate. -/
def rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateOnWrittenSplitDomain : CalculusRule :=
  { rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate with
    id := "integration.rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateOnWrittenSplitDomain"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:13"
    conditions := [.defined (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])),
    .or (.int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.gt (.var "b") (.int 0)),
    .or (.int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.nint (.var "n")),
    .ne (.var "f") (.int 0),
    .or (.nint (.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1))))) (.gt (.var "m") (.int (-1)))] }

noncomputable def rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateOnWrittenSplitDomain.heads : List HeadSemantics := rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate.heads

theorem rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateOnWrittenSplitDomain_holds_real :
    rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateOnWrittenSplitDomain.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateOnWrittenSplitDomain.heads .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have K := PowerDerivativeLaws.realWithHeads E
  have A := PowerAlgebraLaws.real_with_heads E
  have C := TrigAndExpLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateOnWrittenSplitDomain.heads, rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate.heads, rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm.heads]) hE
  simp [rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateOnWrittenSplitDomain, rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, H.head, H.dom, FieldInterpretation.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  generalize I.ext.fn "k" [(n + -1) * 2⁻¹] = k at *
  obtain ⟨hk, h1, h2, hf, hm⟩ := hcs
  have hg : (∃ j : ℤ, k = j) ∨ (0 < b ∧ ¬ ∃ j : ℤ, n = j) := by
    rcases h1 with ⟨-, h⟩ | h
    · exact .inl h
    · rcases h2 with ⟨-, h'⟩ | h'
      · exact .inl h'
      · exact .inr ⟨h, fun ⟨j, hj⟩ => h' j hj⟩
  have hB : ¬IsNonpositiveInteger ((1 + m) * 2⁻¹) := hm.elim
    (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) (fun hm =>
      not_isNonpositiveInteger_iff.2 fun j hj => by
        have h1 : -1 < m := hm
        have h2 : (0 : ℝ) ≤ j := j.cast_nonneg
        linarith)
  have hm1 : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [add_comm, h]; simp⟩
  set q := (n + -1) * 2⁻¹ + -k with hq
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have hb : b ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ p2)
  have ha : a ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ p1)
  have ne2 : ∀ v, P.powDefined (b * I.cos (e + f * v)) n → I.cos (e + f * v) ≠ 0 := fun v hv =>
    right_ne_zero_of_mul (K.ne_zero _ _ hv)
  have c0 := ne2 t p2
  have split := fun v (hv : P.powDefined (b * I.cos (e + f * v)) n) => real_written_trig_split E hg hv
  have hGuard : ∀ᶠ v in 𝓝 t, (∀ p, P.powDefined (I.cos (e + f * v) ^ 2) p) ∧
      I.sin (e + f * v) ^ 2 < 1 := hF2.mono fun v hv => by
    have hp := sq_pos_of_ne_zero (ne2 v hv)
    exact ⟨fun _ => .inl hp, by linarith [C.sq (e + f * v)]⟩
  have hAt := hGuard.self_of_nhds
  have s0 : I.sin (e + f * t) ≠ 0 := right_ne_zero_of_mul (K.ne_zero _ _ p1)
  refine ⟨⟨⟨⟨⟨⟨hk, (split t p2).1⟩, hk,
    hF2.mono fun v hv => (split v hv).2.1⟩, hF1.mono fun v hv => K.defined_add_one hv⟩,
    ⟨hk, hGuard.mono fun _ hv => hv.1 _⟩,
    hGuard.mono fun _ hv => .inl ⟨⟨⟨ha, hf⟩, hm1⟩, A.ne_zero _ _ (hv.1 _)⟩⟩,
    hGuard.mono fun _ hv => .inr ⟨by ring, hB, .inl hv.2⟩⟩, ?_⟩
  have hl : HasDerivAt (fun v => e + f * v) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have ds : HasDerivAt (fun v => I.sin (e + f * v)) (I.cos (e + f * t) * f) t := (C.sin _).comp t hl
  have dc : HasDerivAt (fun v => I.cos (e + f * v)) (-I.sin (e + f * t) * f) t := (C.cos _).comp t hl
  have d1 := K.hasDerivAt_comp_div (f := fun v => b * I.cos (e + f * v)) (p := 2 * q)
    (split t p2).2.1 (dc.const_mul b)
  have d2 := K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) (p := m + 1)
    (K.defined_add_one p1) (ds.const_mul a)
  have d3 := K.hasDerivAt_comp_div (f := fun v => I.cos (e + f * v) ^ 2) (p := q) (hAt.1 _)
    (dc.fun_pow 2)
  have n3 := A.ne_zero _ _ (hAt.1 q)
  have h := (H.hasDerivAt_factor_mul_symm (a := (1 + -n) * 2⁻¹) (b := (1 + m) * 2⁻¹) (c := (3 + m) * 2⁻¹)
    (p := (n + -1) * 2⁻¹) (ρ := (2 * f * I.cos (e + f * t) * (I.sin (e + f * t))⁻¹))
    (y := fun v => P.pow (b * I.cos (e + f * v)) (2 * q) * P.pow (a * I.sin (e + f * v)) (m + 1) *
      (P.pow (I.cos (e + f * v) ^ 2) q)⁻¹) (z := fun v => I.sin (e + f * v) ^ 2) hB (by ring)
    (by ring) hAt.2 (((d1.fun_mul d2).fun_mul (d3.fun_inv n3)).congr_deriv (by
      dsimp only [P] at *
      field_simp
      ring)) ((ds.fun_pow 2).congr_deriv (by push_cast; field_simp))).const_mul
        ((P.pow b (2 * k + 1) * ((m + 1)⁻¹ * (f⁻¹ * a⁻¹))))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  swap
  · have eqOrder : 2 * q = n + -1 + -2 * k := by rw [hq]; ring
    dsimp only
    rw [eqOrder]
    ring
  have e1 : 1 - I.sin (e + f * t) ^ 2 = I.cos (e + f * t) ^ 2 := by
    linear_combination -(C.sq (e + f * t))
  rw [e1, K.pow_add_one m (K.ne_zero _ _ p1)]
  have hs := (split t p2).2.2
  generalize I.cos (e + f * t) = T at *
  generalize I.sin (e + f * t) = U at *
  generalize P.pow (a * U) m = X
  change P.pow b (2 * k + 1) * P.pow (b * T) (2 * q) * (P.pow (T ^ 2) q)⁻¹ *
    P.pow (T ^ 2) ((n + -1) * 2⁻¹) * T = P.pow (b * T) n at hs
  -- Reassociate the differentiated factor so it uses the split identity.
  refine Eq.trans ?_ (congrArg (X * ·) hs)
  dsimp only [P] at *
  field_simp
  ring

private theorem half_not_int (j : ℤ) : (1 / 2 : ℝ) ≠ j := by
  intro h
  have h₀ : (0 : ℤ) < j := by exact_mod_cast (show (0 : ℝ) < j by linarith)
  have h₁ : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
  omega

/-- Nonintegral split and source orders near π/4, with the other order zero. -/
theorem rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateOnWrittenSplitDomain_instance :
    let r := rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateOnWrittenSplitDomain
    let env : String → ℝ := fun s =>
      if s = "e" then Real.pi / 4 else if s = "m" then 0 else if s = "n" then 1 / 2 else 1
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers I P (Function.update env "x" x) r.body := by
  have hp : 0 < Real.sqrt 2 / 2 := by positivity
  have hsin : ∀ᶠ x : ℝ in 𝓝 0, 0 < Real.sin (Real.pi / 4 + x) :=
    ((Real.continuous_sin.comp (continuous_const.add continuous_id)).continuousAt.eventually_const_lt
      (by simp [Real.sin_pi_div_four, hp]))
  have hcos : ∀ᶠ x : ℝ in 𝓝 0, 0 < Real.cos (Real.pi / 4 + x) :=
    ((Real.continuous_cos.comp (continuous_const.add continuous_id)).continuousAt.eventually_const_lt
      (by simp [Real.cos_pi_div_four, hp]))
  simp [rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerateOnWrittenSplitDomain, rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
    PowerExtension.realWithHeads, PowerExtension.real, half_not_int]
  exact ⟨.inr (by simpa [one_div] using half_not_int), hcos.mono fun _ h => .inl h, hsin.mono fun _ h => .inl h⟩

/-- Nonintegral split and source orders near π/4, with the other order zero. -/
theorem rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateOnWrittenSplitDomain_instance :
    let r := rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateOnWrittenSplitDomain
    let env : String → ℝ := fun s =>
      if s = "e" then Real.pi / 4 else if s = "m" then 0 else if s = "n" then 1 / 2 else 1
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers I P (Function.update env "x" x) r.body := by
  have hp : 0 < Real.sqrt 2 / 2 := by positivity
  have hsin : ∀ᶠ x : ℝ in 𝓝 0, 0 < Real.sin (Real.pi / 4 + x) :=
    ((Real.continuous_sin.comp (continuous_const.add continuous_id)).continuousAt.eventually_const_lt
      (by simp [Real.sin_pi_div_four, hp]))
  have hcos : ∀ᶠ x : ℝ in 𝓝 0, 0 < Real.cos (Real.pi / 4 + x) :=
    ((Real.continuous_cos.comp (continuous_const.add continuous_id)).continuousAt.eventually_const_lt
      (by simp [Real.cos_pi_div_four, hp]))
  simp [rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerateOnWrittenSplitDomain, rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
    PowerExtension.realWithHeads, PowerExtension.real, half_not_int]
  exact ⟨.inr (by simpa [one_div] using half_not_int), hsin.mono fun _ h => .inl h, hcos.mono fun _ h => .inl h⟩

end OSR.Rubi
