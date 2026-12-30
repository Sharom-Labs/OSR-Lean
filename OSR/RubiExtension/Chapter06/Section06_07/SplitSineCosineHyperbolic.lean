module

public import OSR.RubiExtension.Chapter06.Section06_07.Statements
import OSR.RubiExtension.Chapter04.Section04_07.AnglePairs
import OSR.RubiExtension.Chapter04.Section04_07.TwoDenominatorSplit
import OSR.Toolkit.LinearCombinationSums
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A3: the closed split for sine denominators -/

namespace OSR.RubiExtension

open OSR OSR.Calculus OSR.Heads Filter Topology Finset

private theorem split_sinecosinehyperbolic_holds {K : Type} [NontriviallyNormedField K] [CharZero K]
    (I : FieldInterpretation K) (P : AnglePair K) (hS : I.fn .sinh = P.S) (hC : I.fn .cosh = P.C)
    (hSd : ∀ z, I.fnDefined .sinh z) (hCd : ∀ z, I.fnDefined .cosh z)
    (neg : ∀ j : ℤ, I.lt (j : K) 0 → j < 0)
    (hk : P.k = -1)
    (hSum : I.ext.GivesMeaning finiteSum.sym finiteSumMeaning)
    (hBin : I.ext.GivesMeaning binomial.sym binomialMeaning) :
    rubiExtension06_07SplitSineCosineHyperbolic.HoldsAwayFromExcludedPoints I := by
  classical
  change ReductionHolds I "x" rubiExtension06_07SplitSineCosineHyperbolic.conditions rubiExtension06_07SplitSineCosineHyperbolic.body
    rubiExtension06_07SplitSineCosineHyperbolic.result rubiExtension06_07SplitSineCosineHyperbolic.integrals
  intro env hc t ht
  simp only [rubiExtension06_07SplitSineCosineHyperbolic, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Condition.Holds, Defined, eval, true_and, Int.cast_zero, Int.cast_neg, Int.cast_one,
    neg_one_mul, ← sub_eq_add_neg, hS, hC, hSd, hCd] at hc
  obtain ⟨hd, ⟨m, hm⟩, hml, ⟨n, hn⟩, hnl, hδ⟩ := hc
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have hmr : m < 0 := neg m (em ▸ hml)
  have hnr : n < 0 := neg n (en ▸ hnl)
  let r := (-m).toNat
  let s := (-n).toNat
  have er : -(r : ℤ) = m := by dsimp [r]; omega
  have es : -(s : ℤ) = n := by dsimp [s]; omega
  have hr : 0 < r := by omega
  have hs : 0 < s := by omega
  let w := r+s-1
  have ew : -m + -n + -1 = (w : ℤ) := by dsimp [w]; omega
  have ewK : -env "m" + -env "n" + -1 = (w : K) := by
    rw [em, en, ← Int.cast_neg, ← Int.cast_neg, ← Int.cast_add]
    exact_mod_cast ew
  simp only [rubiExtension06_07SplitSineCosineHyperbolic, Defined, DefinedArguments, eval, evalArguments,
    Expr.args, Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "m" ≠ "x"),
    Function.update_of_ne (by decide : "n" ≠ "x"), true_and, hm, hn, Option.some.injEq,
    exists_eq_left', hd, hS, hC, hSd, hCd, hmr, hnr] at ht
  let α (v : K) := env "a" + env "b" * v
  let β (v : K) := env "c" + env "b" * v
  let δ := env "a" - env "c"
  have hdiff (v : K) : α v - β v = δ := by dsimp [α, β, δ]; ring
  have phase (v : K) : P.S (α v) * -P.S (β v) + P.C (β v) * P.C (α v) = P.C δ := by
    rw [← hdiff v, P.csub, hk]; ring
  let body := rubiExtension06_07SplitSineCosineHyperbolic.integrals.head!.2
  have read (v : K) (hu : I.ext.fnDefined "u" [v]) (ha : P.S (α v) ≠ 0) (hb : P.C (β v) ≠ 0) :
      Defined I (Function.update env "x" v) body ∧
      eval I (Function.update env "x" v) body =
        I.ext.fn "u" [v] * P.S (α v) ^ m * P.C (β v) ^ n := by
    let F (i : ℤ) := I.ext.fn "u" [v] * ((w.choose i.toNat : ℕ) : K) *
      (-P.S (β v) / P.C δ) ^ i * (P.C (α v) / P.C δ) ^ ((w : ℤ)-i) *
      P.S (α v) ^ (i-r) * P.C (β v) ^ ((w : ℤ)-i-s)
    have sumEq : (∑ i ∈ Icc (0 : ℤ) w, F i) =
        I.ext.fn "u" [v] * P.S (α v) ^ m * P.C (β v) ^ n := by
      rw [Toolkit.sum_Icc_int, show ((w : ℤ)+1).toNat = w+1 by omega, ← er, ← es]
      have e := splitTwoDenominators_sum (P.S (α v)) (P.C (β v)) (-P.S (β v)) (P.C (α v))
        (P.C δ) r s hr hs ha hb hδ (phase v)
      change _ = _ at e
      rw [mul_assoc, e, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      simp only [F, Int.toNat_natCast]
      ring
    have ranges : sumRange (0 : K) (w : K) = Icc (0 : ℤ) w := by
      simpa using (sumRange_cast (α := K) 0 (w : ℚ))
    have hW (i : ℤ) : I.toInt? ((w : K) - i) = some ((w : ℤ)-i) := by
      rw [← Int.cast_natCast, ← Int.cast_sub, I.toInt?_cast]
    have hA (i : ℤ) : I.toInt? ((i : K) - -env "m") = some (i-r) := by
      rw [em, ← er, Int.cast_neg, neg_neg, ← Int.cast_natCast, ← Int.cast_sub, I.toInt?_cast]
    have hB (i : ℤ) : I.toInt? ((w : K) - i - -env "n") = some ((w : ℤ)-i-s) := by
      rw [en, ← es, Int.cast_neg, neg_neg, ← Int.cast_natCast, ← Int.cast_natCast,
        ← Int.cast_sub, ← Int.cast_sub, I.toInt?_cast]
    have hminus : I.toInt? (-1 : K) = some (-1) := by simp
    simp only [body, rubiExtension06_07SplitSineCosineHyperbolic, List.head!_cons, Defined, DefinedArguments,
      DefinedSomewhere, eval, evalBodiesAsFunctions, evalBodies, evalArguments, Expr.args,
      Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
      Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
      Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Function.update_of_ne (by decide : "a" ≠ "i"), Function.update_of_ne (by decide : "b" ≠ "i"),
      Function.update_of_ne (by decide : "c" ≠ "i"), Function.update_of_ne (by decide : "x" ≠ "i"),
      Function.update_of_ne (by decide : "m" ≠ "i"), Function.update_of_ne (by decide : "n" ≠ "i"),
      Int.cast_zero, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, ewK,
      hS, hC, hSd, hCd, hminus, Option.some.injEq, exists_eq_left',
      true_and, and_true]
    -- The binder's domain requires its body at each index, and at some index.
    have ewK' : -env "m" - env "n" - 1 = (w : K) := by
      simpa only [sub_eq_add_neg] using ewK
    rw [ewK']
    change (_ ∧ I.ext.bindDefined finiteSum.sym _ _) ∧ I.ext.bind finiteSum.sym _ _ = _
    rw [(hSum.2 _ _), hSum.1]
    simp only [finiteSumMeaning, ranges]
    have hBin' (i : ℤ) := hBin [(w : K), (i : K)]
    have bdom (i : ℤ) (hi : 0 ≤ i) :
        I.ext.headDefined binomial.sym [(w : K), (i : K)] := by
      apply (hBin' i).2.mpr
      exact ⟨⟨w, rfl⟩, ⟨i.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hi]⟩⟩
    have dom (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ w) :
        ((((I.ext.fnDefined "u" [v] ∧ I.ext.headDefined binomial.sym [(w : K), (i : K)]) ∧
          ((-1 : ℤ) < 0 → P.C δ ≠ 0) ∧ ∃ j, I.toInt? (i : K) = some j ∧
            (j < 0 → -P.S (β v) * P.C δ ^ (-1 : ℤ) ≠ 0)) ∧
          ((-1 : ℤ) < 0 → P.C δ ≠ 0) ∧ ∃ j, I.toInt? ((w : K) - i) = some j ∧
            (j < 0 → P.C (α v) * P.C δ ^ (-1 : ℤ) ≠ 0)) ∧
          (∃ j, I.toInt? ((i : K) - -env "m") = some j ∧ (j < 0 → P.S (α v) ≠ 0))) ∧
          ∃ j, I.toInt? ((w : K) - i - -env "n") = some j ∧ (j < 0 → P.C (β v) ≠ 0) := by
      exact ⟨⟨⟨⟨⟨hu, bdom i hi⟩, fun _ => hδ,
          i, I.toInt?_cast i, fun h => (not_lt_of_ge hi h).elim⟩,
          fun _ => hδ, _, hW i, fun h => (not_lt_of_ge (sub_nonneg.mpr hi') h).elim⟩,
          _, hA i, fun _ => ha⟩, _, hB i, fun _ => hb⟩
    refine ⟨⟨⟨(0 : ℤ), dom 0 (le_refl 0) (Int.natCast_nonneg w)⟩,
      ⟨⟨0, by simp⟩, ⟨(w : ℚ), by simp⟩, ?_⟩⟩, ?_⟩
    · intro i hi
      exact dom i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    · refine (sum_congr rfl fun i hi => ?_).trans sumEq
      have hi' := (mem_Icc.mp hi).1
      have e : I.ext.head binomial.sym [(w : K), (i : K)] = ((w.choose i.toNat : ℕ) : K) := by
        have hc : (i.toNat : K) = (i : K) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hi']
        have he := (hBin' i).1
        change _ = ((natValue (w : K)).choose (natValue (i : K)) : K) at he
        simpa only [← hc, natValue_cast] using he
      simp only [I.toInt?_cast, hW, hA, hB, ← div_eq_mul_inv, zpow_neg_one]
      change _ = F i
      dsimp only [F]
      rw [show ({ cd := "combinat1", name := "binomial" } : OpenMathSymbol) = binomial.sym from rfl, e]
  refine ⟨?_, ?_⟩
  · simp only [rubiExtension06_07SplitSineCosineHyperbolic, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    filter_upwards [ht] with v hv
    exact (read v hv.1.1 (hv.1.2 trivial) (hv.2 trivial)).1
  · intro Φ hΦ
    have hs := ht.self_of_nhds
    have e := (read t hs.1.1 (hs.1.2 trivial) (hs.2 trivial)).2
    have hh : HasDerivAt (Φ "I1") _ t := hΦ ("I1", body) (by simp [body, rubiExtension06_07SplitSineCosineHyperbolic])
    simp only [rubiExtension06_07SplitSineCosineHyperbolic, assignmentWithIntegralValues, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, eval, Defined, Function.update_of_ne (by decide : "I1" ≠ "x"),
      Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
      Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
      Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "m" ≠ "x"),
      Function.update_of_ne (by decide : "n" ≠ "x"), Expr.args, evalArguments, hm, hn, hd, hS, hC, hSd, hCd, ite_true, true_and]
    exact ⟨Eventually.of_forall fun _ => trivial, e ▸ hh⟩

theorem rubiExtension06_07SplitSineCosineHyperbolic_holds_real :
    rubiExtension06_07SplitSineCosineHyperbolic.HoldsForIntegerExponentsWithHeads rubiExtension06_07SplitSineCosineHyperbolic.heads .real := by
  refine ⟨by simp [rubiExtension06_07SplitSineCosineHyperbolic.heads, AllHeadsHaveMeaning, finiteSum, binomial], ?_⟩
  intro E hE
  refine split_sinecosinehyperbolic_holds (FieldInterpretation.real.withHeadInterpretation E) hyperbolicReal rfl rfl (fun _ => trivial) (fun _ => trivial)
    (fun j h => ?_) rfl (hE finiteSum (by simp [rubiExtension06_07SplitSineCosineHyperbolic.heads]) _ rfl)
    (hE binomial (by simp [rubiExtension06_07SplitSineCosineHyperbolic.heads]) _ rfl)
  exact_mod_cast (show (j : ℝ) < 0 from h)

theorem rubiExtension06_07SplitSineCosineHyperbolic_holds_complex :
    rubiExtension06_07SplitSineCosineHyperbolic.HoldsForIntegerExponentsWithHeads rubiExtension06_07SplitSineCosineHyperbolic.heads .complex := by
  refine ⟨by simp [rubiExtension06_07SplitSineCosineHyperbolic.heads, AllHeadsHaveMeaning, finiteSum, binomial], ?_⟩
  intro E hE
  refine split_sinecosinehyperbolic_holds (FieldInterpretation.complex.withHeadInterpretation E) hyperbolicComplex rfl rfl (fun _ => trivial) (fun _ => trivial)
    (fun j h => ?_) rfl (hE finiteSum (by simp [rubiExtension06_07SplitSineCosineHyperbolic.heads]) _ rfl)
    (hE binomial (by simp [rubiExtension06_07SplitSineCosineHyperbolic.heads]) _ rfl)
  have hj : ((j : ℂ).re) < (0 : ℂ).re := h.2.2
  simpa using hj

end OSR.RubiExtension
