module

public import OSR.RubiExtension.Chapter06.Section06_07.Statements
import OSR.RubiExtension.Chapter04.Section04_07.AnglePairs
import OSR.Toolkit.LinearCombinationSums
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A4: ExpandCosineAtCosine -/

namespace OSR.RubiExtension

open OSR OSR.Calculus OSR.Heads Filter Topology Finset

private theorem expand_11_holds {K : Type} [NontriviallyNormedField K] [CharZero K]
    (I : FieldInterpretation K) (P : AnglePair K) (hS : I.fn .sinh = P.S) (hC : I.fn .cosh = P.C)
    (hSd : ∀ z, I.fnDefined .sinh z) (hCd : ∀ z, I.fnDefined .cosh z)
    (hk : P.k = -1)
    (neg : ∀ j : ℤ, I.lt (j : K) 0 → j < 0)
    (pos : ∀ j : ℤ, I.lt 0 (j : K) → 0 < j)
    (hSum : I.ext.GivesMeaning finiteSum.sym finiteSumMeaning)
    (hBin : I.ext.GivesMeaning binomial.sym binomialMeaning) :
    rubiExtension06_07ExpandCosineAtCosine.HoldsAwayFromExcludedPoints I := by
  classical
  change ReductionHolds I "x" rubiExtension06_07ExpandCosineAtCosine.conditions rubiExtension06_07ExpandCosineAtCosine.body
    rubiExtension06_07ExpandCosineAtCosine.result rubiExtension06_07ExpandCosineAtCosine.integrals
  intro env hc t ht
  simp only [rubiExtension06_07ExpandCosineAtCosine, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Condition.Holds, Defined, eval, true_and, Int.cast_zero] at hc
  obtain ⟨hd, -, ⟨p, hp⟩, hpl, ⟨m, hm⟩, hml⟩ := hc
  have ep := (I.toInt?_eq _ _).1 hp
  have hmr := neg m ((I.toInt?_eq _ _).1 hm ▸ hml)
  have hpr := pos p (ep ▸ hpl)
  lift p to ℕ using hpr.le with p
  have hpn : ¬ (↑p : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg p)
  simp only [rubiExtension06_07ExpandCosineAtCosine, Defined, DefinedArguments, eval, evalArguments,
    Expr.args, Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "m" ≠ "x"),
    Function.update_of_ne (by decide : "p" ≠ "x"), true_and, hp, hm, Option.some.injEq,
    exists_eq_left', hd, hS, hC, hSd, hCd, hpn, hmr, false_implies, and_true] at ht
  let α (v : K) := env "a" + env "b" * v
  let β (v : K) := env "c" + env "b" * v
  let δ := env "a" - env "c"
  have hangle (v : K) : α v = δ + β v := by dsimp [α, β, δ]; ring
  let body := rubiExtension06_07ExpandCosineAtCosine.integrals.head!.2
  have read (v : K) (hu : I.ext.fnDefined "u" [v]) (hb : P.C (β v) ≠ 0) :
      Defined I (Function.update env "x" v) body ∧
      eval I (Function.update env "x" v) body =
        I.ext.fn "u" [v] * P.C (α v) ^ (p : ℤ) * P.C (β v) ^ m := by
    let L := P.C δ * P.C (β v)
    let R := P.S δ * P.S (β v)
    let F (i : ℤ) := I.ext.fn "u" [v] * ((p.choose i.toNat : ℕ) : K) * L ^ i * R ^ ((p : ℤ)-i) * P.C (β v) ^ m
    have sumEq : (∑ i ∈ Icc (0 : ℤ) p, F i) =
        I.ext.fn "u" [v] * P.C (α v) ^ (p : ℤ) * P.C (β v) ^ m := by
      have e : P.C (α v) = L+R := by
        rw [hangle, P.cadd, hk]
        dsimp only [L, R]
        ring
      rw [Toolkit.sum_Icc_int, show ((p : ℤ)+1).toNat = p+1 by omega, e, zpow_natCast,
        add_pow, mul_sum, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have ei : ((↑(p-i) : ℤ)) = ↑p-↑i := by have h := mem_range.mp hi; omega
      simp only [F, Int.toNat_natCast, ← ei, zpow_natCast]
      ring
    have ranges : sumRange (0 : K) (p : K) = Icc (0 : ℤ) p := by
      simpa using (sumRange_cast (α := K) 0 (p : ℚ))
    have hW (i : ℤ) : I.toInt? ((p : K) - i) = some ((p : ℤ)-i) := by
      rw [← Int.cast_natCast, ← Int.cast_sub, I.toInt?_cast]
    have eP : env "p" = (p : K) := by simpa using ep
    simp only [body, rubiExtension06_07ExpandCosineAtCosine, List.head!_cons, Defined, DefinedArguments,
      DefinedSomewhere, eval, evalBodiesAsFunctions, evalBodies, evalArguments, Expr.args,
      Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
      Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
      Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
      Function.update_of_ne (by decide : "a" ≠ "i"), Function.update_of_ne (by decide : "b" ≠ "i"),
      Function.update_of_ne (by decide : "c" ≠ "i"), Function.update_of_ne (by decide : "x" ≠ "i"),
      Function.update_of_ne (by decide : "m" ≠ "i"), Function.update_of_ne (by decide : "p" ≠ "i"),
      Int.cast_zero, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, eP,
      hS, hC, hSd, hCd, hm, Option.some.injEq, exists_eq_left', true_and, and_true]
    change (_ ∧ I.ext.bindDefined finiteSum.sym _ _) ∧ I.ext.bind finiteSum.sym _ _ = _
    rw [(hSum.2 _ _), hSum.1]
    simp only [finiteSumMeaning, ranges]
    have hBin' (i : ℤ) := hBin [(p : K), (i : K)]
    have dom (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ p) :
        (((I.ext.fnDefined "u" [v] ∧ I.ext.headDefined binomial.sym [(p : K), (i : K)]) ∧
          (∃ j, I.toInt? (i : K) = some j ∧ (j < 0 → L ≠ 0))) ∧
          (∃ j, I.toInt? ((p : K) - i) = some j ∧ (j < 0 → R ≠ 0))) ∧
          (m < 0 → P.C (β v) ≠ 0) := by
      refine ⟨⟨⟨⟨hu, (hBin' i).2.mpr ?_⟩, i, I.toInt?_cast i, fun h => (not_lt_of_ge hi h).elim⟩,
          _, hW i, fun h => (not_lt_of_ge (sub_nonneg.mpr hi') h).elim⟩, fun _ => hb⟩
      exact ⟨⟨p, rfl⟩, ⟨i.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hi]⟩⟩
    refine ⟨⟨⟨(0 : ℤ), dom 0 (le_refl 0) (Int.natCast_nonneg p)⟩,
      ⟨⟨0, by simp⟩, ⟨(p : ℚ), by simp⟩, ?_⟩⟩, ?_⟩
    · intro i hi
      exact dom i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    · refine (sum_congr rfl fun i hi => ?_).trans sumEq
      have hi' := (mem_Icc.mp hi).1
      have e : I.ext.head binomial.sym [(p : K), (i : K)] = ((p.choose i.toNat : ℕ) : K) := by
        have hc : (i.toNat : K) = (i : K) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hi']
        have he := (hBin' i).1
        change _ = ((natValue (p : K)).choose (natValue (i : K)) : K) at he
        simpa only [← hc, natValue_cast] using he
      simp only [I.toInt?_cast, hW]
      change _ = F i
      dsimp only [F]
      rw [show ({ cd := "combinat1", name := "binomial" } : OpenMathSymbol) = binomial.sym from rfl, e]
  refine ⟨?_, ?_⟩
  · simp only [rubiExtension06_07ExpandCosineAtCosine, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    filter_upwards [ht] with v hv
    exact (read v hv.1 (hv.2 trivial)).1
  · intro Φ hΦ
    have hs := ht.self_of_nhds
    have e := (read t hs.1 (hs.2 trivial)).2
    have hh : HasDerivAt (Φ "I1") _ t := hΦ ("I1", body) (by simp [body, rubiExtension06_07ExpandCosineAtCosine])
    simp only [rubiExtension06_07ExpandCosineAtCosine, assignmentWithIntegralValues, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, eval, Defined, Function.update_of_ne (by decide : "I1" ≠ "x"),
      Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
      Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
      Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
      Function.update_of_ne (by decide : "m" ≠ "x"), Expr.args, evalArguments, hp, hm, hd, hS, hC, hSd, hCd, ite_true, true_and]
    exact ⟨Eventually.of_forall fun _ => trivial, e ▸ hh⟩

theorem rubiExtension06_07ExpandCosineAtCosine_holds_real :
    rubiExtension06_07ExpandCosineAtCosine.HoldsForIntegerExponentsWithHeads rubiExtension06_07ExpandCosineAtCosine.heads .real := by
  refine ⟨by simp [rubiExtension06_07ExpandCosineAtCosine.heads, AllHeadsHaveMeaning, finiteSum, binomial], ?_⟩
  intro E hE
  refine expand_11_holds (FieldInterpretation.real.withHeadInterpretation E) hyperbolicReal rfl rfl (fun _ => trivial) (fun _ => trivial)
    rfl (fun j h => ?_) (fun j h => ?_) (hE finiteSum (by simp [rubiExtension06_07ExpandCosineAtCosine.heads]) _ rfl)
    (hE binomial (by simp [rubiExtension06_07ExpandCosineAtCosine.heads]) _ rfl)
  · exact_mod_cast (show (j : ℝ) < 0 from h)
  · exact_mod_cast (show (0 : ℝ) < j from h)

theorem rubiExtension06_07ExpandCosineAtCosine_holds_complex :
    rubiExtension06_07ExpandCosineAtCosine.HoldsForIntegerExponentsWithHeads rubiExtension06_07ExpandCosineAtCosine.heads .complex := by
  refine ⟨by simp [rubiExtension06_07ExpandCosineAtCosine.heads, AllHeadsHaveMeaning, finiteSum, binomial], ?_⟩
  intro E hE
  refine expand_11_holds (FieldInterpretation.complex.withHeadInterpretation E) hyperbolicComplex rfl rfl (fun _ => trivial) (fun _ => trivial)
    rfl (fun j h => ?_) (fun j h => ?_) (hE finiteSum (by simp [rubiExtension06_07ExpandCosineAtCosine.heads]) _ rfl)
    (hE binomial (by simp [rubiExtension06_07ExpandCosineAtCosine.heads]) _ rfl)
  · have hj : ((j : ℂ).re) < (0 : ℂ).re := h.2.2
    simpa using hj
  · have hj : (0 : ℂ).re < ((j : ℂ).re) := h.2.2
    simpa using hj

end OSR.RubiExtension
