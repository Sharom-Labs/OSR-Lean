module

public import OSR.Rubi.C4.S4_7_5.Stated
public import OSR.Rubi.C4.S4_7_5.Stated3
public import OSR.Toolkit.GeneralRoot
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.7.5: sums of sines with linear arguments -/

namespace OSR.Rubi.S4_7_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule77_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" rule77.conditions rule77.body rule77.result rule77.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule77, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨h1, a0, -, b0, -⟩ := hc
  have hι : (b * a⁻¹) ^ 2 = -1 := by
    field_simp
    linear_combination h1
  have e : a * I.exp (-1 * a * b⁻¹ * (c + d * x)) = a * I.cos (c + d * x) + b * I.sin (c + d * x) := by
    rw [H.exp hι (v := -1 * a * b⁻¹ * (c + d * x)) (u := c + d * x) (by
      field_simp
      linear_combination -(c + d * x) * h1)]
    field_simp
  rw [e]
  exact ⟨⟨hF.1, b0, hF.2⟩, rfl⟩

theorem rule77_v2fractional_complex : CRule.HoldsFX rule77.heads rule77 .complex :=
  ⟨by simp [Supported, rule77.heads], fun E _ => rule77_linear (.complexWith E) (.complexWith E)⟩

theorem rule12_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (D : ReadsDenominator I) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  obtain ⟨-, -, d0, -, h1, hq, -⟩ := hc
  obtain ⟨-, q, hq⟩ := hq
  simp only [evalF, Int.reduceNeg, Int.cast_neg, Int.cast_one, zpow_neg, zpow_ofNat, pow_one, L.pow.pow_neg_one] at hq
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" = p at *
  have hdd := L.pow.defined_neg_one d0
  obtain ⟨h₁, h₂⟩ := D [(q : 𝕜)]
  replace h₂ := h₂.2 ⟨q, rfl⟩
  have hN : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  simp only [L.pow.pow_neg_one, hq, h₁, Heads.ratValue?_cast, Rat.cast_natCast, Int.cast_natCast, Option.map_some, Option.getD_some]
  push_cast
  generalize (q.den : 𝕜) = N at *
  rw [show N * (c * N⁻¹ + d * x * N⁻¹) = c + d * x by field_simp,
    show N * f * (c * N⁻¹ + d * x * N⁻¹) * d⁻¹ = e + f * x by field_simp; linear_combination -h1]
  simp only [hN, d0, hdd, h₂, hF, not_false_eq_true, true_and, and_true, or_true]

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads, Heads.denominator], fun E hE =>
    rule12_linear (.realWith E) (hE Heads.denominator (by simp [rule12.heads]) _ rfl)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads, Heads.denominator], fun E hE =>
    rule12_linear (.complexWith E) (hE Heads.denominator (by simp [rule12.heads]) _ rfl)⟩

end OSR.Rubi.S4_7_5
