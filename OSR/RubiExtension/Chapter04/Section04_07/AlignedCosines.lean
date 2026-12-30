module

public import OSR.RubiExtension.Chapter04.Section04_07.Statements
public import OSR.RubiExtension.Chapter04.Section04_07.AnglePairs
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A2: proportional sine factors -/

namespace OSR.RubiExtension

open OSR OSR.Calculus Filter Topology

/-- At any orders for which the powers are defined, proportional sines combine.
The factor is the cosine of the phase difference, not an assumed sign. -/
theorem AnglePair.alignedCosines {K : Type} [Field K] (P : AnglePair K) (a b c x : K)
    (m n : ℤ) (hδ : P.S (a-c) = 0)
    (hm : m < 0 → P.C (a+b*x) ≠ 0) (hn : n < 0 → P.C (c+b*x) ≠ 0) :
    (m+n < 0 → P.C (c+b*x) ≠ 0) ∧
      P.C (a+b*x) ^ m * P.C (c+b*x) ^ n = P.C (a-c) ^ m * P.C (c+b*x) ^ (m+n) := by
  have e : P.C (a+b*x) = P.C (a-c) * P.C (c+b*x) := by
    rw [show a+b*x = (a-c) + (c+b*x) by ring, P.cadd, hδ, mul_zero, zero_mul, sub_zero]
  have hV : m < 0 → P.C (c+b*x) ≠ 0 := fun h hz => hm h (by rw [e, hz, mul_zero])
  refine ⟨fun h => if hm' : m < 0 then hV hm' else hn (by omega), ?_⟩
  rw [e, mul_zpow, mul_assoc]
  by_cases hv : P.C (c+b*x) = 0
  · have hm' : 0 ≤ m := le_of_not_gt fun h => hV h hv
    have hn' : 0 ≤ n := le_of_not_gt fun h => hn h hv
    lift m to ℕ using hm'
    lift n to ℕ using hn'
    simp only [← Int.natCast_add, zpow_natCast, pow_add]
  · rw [zpow_add₀ hv]

private theorem aligned_cosines_holds {K : Type} [NontriviallyNormedField K] [CharZero K]
    (I : FieldInterpretation K) (P : AnglePair K) (hS : I.sin = P.S) (hC : I.cos = P.C) :
    rubiExtension04_07AlignedCosines.HoldsAwayFromExcludedPoints I := by
  classical
  change ReductionHolds I "x" rubiExtension04_07AlignedCosines.conditions
    rubiExtension04_07AlignedCosines.body rubiExtension04_07AlignedCosines.result
    rubiExtension04_07AlignedCosines.integrals
  intro env hc t ht
  simp only [rubiExtension04_07AlignedCosines, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Condition.Holds, Defined, eval, true_and, Int.cast_zero, Int.cast_neg, Int.cast_one,
    neg_one_mul, ← sub_eq_add_neg, hS, hC] at hc
  obtain ⟨hd, ⟨m, hm⟩, ⟨n, hn⟩, hδ⟩ := hc
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have hmn : I.toInt? (env "m" + env "n") = some (m+n) := by
    rw [em, en, ← Int.cast_add, I.toInt?_cast]
  simp only [rubiExtension04_07AlignedCosines, Defined, DefinedArguments, eval, evalArguments,
    Expr.args, Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "m" ≠ "x"),
    Function.update_of_ne (by decide : "n" ≠ "x"), true_and, hm, hn, Option.some.injEq,
    exists_eq_left, exists_eq_left', hd, hS, hC] at ht
  have point (v : K) (hu : (I.ext.fnDefined "u" [v] ∧
      (m < 0 → P.C (env "a" + env "b" * v) ≠ 0)) ∧
      (n < 0 → P.C (env "c" + env "b" * v) ≠ 0)) :=
    P.alignedCosines (env "a") (env "b") (env "c") v m n hδ hu.1.2 hu.2
  simp only [rubiExtension04_07AlignedCosines, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
    Defined, DefinedArguments, eval, evalArguments, Expr.args, Function.update_self,
    Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
    hm, hn, hmn, Option.some.injEq, exists_eq_left, exists_eq_left', true_and, hd, hS, hC]
  refine ⟨ht.mono fun v hv => ⟨hv.1.1, (point v hv).1⟩, ?_⟩
  intro Φ hΦ
  simp only [assignmentWithIntegralValues, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "I1" ≠ "x"),
    ite_true, show ("a" = "I1") = False by decide,
    show ("c" = "I1") = False by decide, show ("m" = "I1") = False by decide, ite_false, hm, Option.some.injEq, exists_eq_left, exists_eq_left', and_true, hS, hC,
    Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg]
  refine ⟨Eventually.of_forall fun _ _ => P.c_ne_zero_of_s_eq_zero hδ, ?_⟩
  convert hΦ.const_mul (P.C (env "a" - env "c") ^ m) using 1
  rw [mul_assoc, (point t ht.self_of_nhds).2]
  ring

theorem rubiExtension04_07AlignedCosines_holds_real :
    rubiExtension04_07AlignedCosines.HoldsForIntegerExponentsWithHeads rubiExtension04_07AlignedCosines.heads .real :=
  ⟨by simp [rubiExtension04_07AlignedCosines.heads, AllHeadsHaveMeaning], fun E _ =>
    aligned_cosines_holds (FieldInterpretation.real.withHeadInterpretation E) circularReal rfl rfl⟩

theorem rubiExtension04_07AlignedCosines_holds_complex :
    rubiExtension04_07AlignedCosines.HoldsForIntegerExponentsWithHeads rubiExtension04_07AlignedCosines.heads .complex :=
  ⟨by simp [rubiExtension04_07AlignedCosines.heads, AllHeadsHaveMeaning], fun E _ =>
    aligned_cosines_holds (FieldInterpretation.complex.withHeadInterpretation E) circularComplex rfl rfl⟩

end OSR.RubiExtension
