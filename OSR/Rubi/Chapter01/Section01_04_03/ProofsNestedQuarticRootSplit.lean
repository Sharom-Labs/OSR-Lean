module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules033To059
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.String
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.NestedQuarticRootSplit
import OSR.Toolkit.QuarticRootFactors

@[expose] public section
noncomputable section

/-! # Rubi 1.4.3 #33: splitting the square root nested over a quartic -/

namespace OSR.Rubi

open Lean.Parser.Tactic
open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

local notation "𝕀" E => FieldInterpretation.complex.withHeadInterpretation E
local notation "𝕡" E => PowerExtension.complexWithHeads E
local notation "printed" => rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion

private theorem nested_quartic_root_value (E : HeadInterpretation ℂ) (z : ℂ) :
    (𝕀 E).root z 2 = ComplexFunctions.sqrt z := by
  simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex]

private theorem nested_quartic_pow_four (E : HeadInterpretation ℂ) (z : ℂ) : (𝕡 E).pow z 4 = z ^ 4 := by
  change z ^ (4 : ℂ) = z ^ (4 : ℕ)
  norm_cast

local macro "read_nested_quartic" loc:(location)? : tactic =>
  `(tactic| simp only [rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion,
    DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    ConditionHoldsWithPowers, Function.update_apply, dite_true, dite_false, ite_true, ite_false, String.reduceEq, not_false_eq_true,
    Expr.closed, Bool.false_eq_true, Bool.and_false, Bool.false_and, false_and, false_or, true_and, and_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg, nested_quartic_root_value,
    nested_quartic_pow_four, complex_root_two_defined_iff, List.getElem_cons_succ, List.getElem_cons_zero,
    Expr.args] $[$loc]?)

private theorem nested_quartic_positive {E : HeadInterpretation ℂ} {a : ℂ} (h : (𝕀 E).lt 0 a) :
    ∃ s : ℝ, 0 < s ∧ a = s :=
  ⟨a.re, by simpa using h.2.2, Complex.ext (by simp) (by simpa using h.2.1)⟩

private theorem nested_quartic_radical_read (E : HeadInterpretation ℂ) (ρ : String → ℂ)
    (ha : (𝕀 E).lt 0 (ρ "a")) (he : ρ "e" = ρ "b" ^ 2) (x : ℂ)
    (h : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (printed).body) :
    let w := ρ "b" * x ^ 2
    let R := ComplexFunctions.sqrt (ρ "a" + ρ "e" * x ^ 4)
    let a := ComplexFunctions.sqrt (ρ "a") - Complex.I * w
    let b := ComplexFunctions.sqrt (ρ "a") + Complex.I * w
    a ∈ Complex.slitPlane ∧ b ∈ Complex.slitPlane ∧
      ComplexFunctions.sqrt (w + R) * R⁻¹ =
        (1 - Complex.I) / 2 * (ComplexFunctions.sqrt a)⁻¹ + (1 + Complex.I) / 2 * (ComplexFunctions.sqrt b)⁻¹ := by
  have h2 := (PowerDerivativeLaws.complexWithHeads E).pow_two
  have hA : ∃ s : ℝ, 0 < s ∧ ρ "a" = s := nested_quartic_positive ha
  obtain ⟨s, hs, hS⟩ := hA
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.2 hs
  have eR : (r : ℂ) ^ 2 = ρ "a" := by rw [hS, ← Complex.ofReal_pow, Real.sq_sqrt hs.le]
  have eS : ComplexFunctions.sqrt (ρ "a") = (r : ℂ) :=
    complex_functions_sqrt_eq_of_sq_eq (by simpa using hr) eR
  have fac : ρ "a" + ρ "e" * x ^ 4 = (r : ℂ) ^ 2 + (ρ "b" * x ^ 2) ^ 2 := by rw [eR, he]; ring
  read_nested_quartic at h
  simp only [h2] at h
  have hn : ComplexFunctions.sqrt (ρ "a" + ρ "e" * x ^ 4) ≠ 0 := by
    rcases h.2.2 with ⟨_, _, hz⟩ | hz
    · rename_i n hInt
      have one : (𝕀 E).toInt? (-1) = some (-1) := by simp
      have e := Option.some.inj (one.symm.trans hInt)
      exact hz (by cases e; decide)
    · exact (PowerDerivativeLaws.complexWithHeads E).ne_zero _ _ hz
  have hslit := h.2.1.2.resolve_right (fun hh => hn (by rw [hh]; simp [ComplexFunctions.sqrt]))
  rw [fac] at hslit
  simpa only [eS, fac, div_eq_mul_inv] using nested_quartic_root_split hr hslit

private theorem nested_quartic_guards (E : HeadInterpretation ℂ) (ρ : String → ℂ)
    (hc : ∀ c ∈ (printed).conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ c) :
    (𝕀 E).lt 0 (ρ "a") ∧ ρ "e" = ρ "b" ^ 2 := by
  have ha := hc ((printed).conditions[1]) (List.getElem_mem (by decide))
  have he := hc ((printed).conditions[0]) (List.getElem_mem (by decide))
  simp only [rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion,
    List.getElem_cons_succ, List.getElem_cons_zero] at ha he
  read_nested_quartic at ha he
  exact ⟨ha, by simpa only [(PowerDerivativeLaws.complexWithHeads E).pow_two] using he.2⟩

/-- The two inverse quadratic roots use the same domain as the source; their
weighted sum is its radical factor. -/
theorem rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion.heads printed .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion.heads,
    imaginaryUnit], ?_⟩
  intro E hE
  have hi := hE imaginaryUnit (by simp [rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion.heads]) _ rfl []
  have hiD : E.headDefined ⟨"nums1", "i"⟩ [] := hi.2.2 rfl
  have hiV : E.head ⟨"nums1", "i"⟩ [] = Complex.I := hi.1
  have ext : (𝕀 E).ext = E := rfl
  change ReductionHoldsForAllExponents (𝕀 E) (𝕡 E) "x" (printed).conditions (printed).body (printed).result (printed).integrals
  intro ρ hc t hF
  obtain ⟨ha, he⟩ := nested_quartic_guards E ρ hc
  let i₁ := (printed).integrals[0]
  let i₂ := (printed).integrals[1]
  have h2 := (PowerDerivativeLaws.complexWithHeads E).pow_two
  have hn := fun x hx => nested_quartic_radical_read E ρ ha he x hx
  have haS : ρ "a" ∈ Complex.slitPlane := by
    obtain ⟨s, hs, e⟩ := nested_quartic_positive ha
    rw [e]; exact Complex.ofReal_mem_slitPlane.2 hs
  refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · intro i hi
    have hi' : i = i₁ ∨ i = i₂ := by simpa [i₁, i₂, rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion] using hi
    refine hF.mono fun x hx => ?_
    obtain ⟨s₁, s₂, _⟩ := hn x hx
    have hM := hx.1.1.2.2.resolve_left (by simp)
    rcases hi' with rfl | rfl
    all_goals
      dsimp only [i₁, i₂]
      read_nested_quartic
      simp only [h2, ext, Expr.args, DefinedArgumentsWithPowers,
        evalArgumentsWithPowers, hiD, hiV, true_and, one_mul, neg_one_mul, neg_mul, mul_assoc, ← sub_eq_add_neg, and_true]
      refine ⟨hM, ⟨⟨.inl haS, .inl ⟨2, by simp, by omega⟩⟩, .inl (by assumption)⟩,
        .inl ⟨-1, by simp, fun _ => ?_⟩⟩
      intro e
      first
      | have H := re_sqrt_pos_of_mem_slitPlane s₁
        rw [e, Complex.zero_re] at H
        exact (lt_irrefl _ H)
      | have H := re_sqrt_pos_of_mem_slitPlane s₂
        rw [e, Complex.zero_re] at H
        exact (lt_irrefl _ H)
  · refine .of_forall fun x => ?_
    read_nested_quartic
    simp only [ext, hiD, true_and, and_true]
    constructor <;> exact .inl ⟨-1, by simp, fun _ => by norm_num⟩
  · have hd₁ := hΦ i₁ (by exact List.mem_cons_self ..)
    have hd₂ := hΦ i₂ (by exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hs := (hn t hF.self_of_nhds).2.2
    dsimp only [i₁, i₂] at hd₁ hd₂
    read_nested_quartic at hd₁ hd₂ ⊢
    simp only [(PowerDerivativeLaws.complexWithHeads E).pow_neg_one, h2, ext,
      hiV, one_mul, neg_one_mul, neg_mul, mul_assoc, ← sub_eq_add_neg, ← div_eq_mul_inv,
      assignmentWithIntegralValues, Function.update_apply, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, String.reduceEq, not_false_eq_true, dite_false, ite_true, ite_false, true_or, or_true] at hd₁ hd₂ ⊢
    have H := (hd₁.const_mul ((1 - Complex.I) / 2)).add (hd₂.const_mul ((1 + Complex.I) / 2))
    convert H using 1
    let M := (𝕡 E).pow (ρ "c" + ρ "d" * t) (ρ "m")
    have hv := congrArg (M * ·) hs
    simpa only [M, div_eq_mul_inv, mul_add, add_mul, mul_left_comm, mul_comm, mul_assoc] using hv

/-- All parameters equal to one give a defined source near `x = 0`. -/
theorem rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion_applies_complex (E : HeadInterpretation ℂ) :
    ∃ ρ : String → ℂ,
      (∀ c ∈ (printed).conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ c) ∧
      ∀ᶠ x : ℂ in 𝓝 0, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (printed).body := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro c hc
    simp only [rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals read_nested_quartic
    · exact ⟨.inl ⟨2, by simp, by omega⟩, by simp [(PowerDerivativeLaws.complexWithHeads E).pow_two]⟩
    · norm_num [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
    all_goals exact one_ne_zero
  · let R := fun x : ℂ => 1 + x ^ 4
    let U := fun x : ℂ => x ^ 2 + ComplexFunctions.sqrt (R x)
    have atR : R 0 = 1 := by simp [R]
    have atU : U 0 = 1 := by simp [U, atR, ComplexFunctions.sqrt]
    have p : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
    have hR : ContinuousAt R 0 := by dsimp [R]; fun_prop
    have cS : ContinuousAt ComplexFunctions.sqrt (R 0) := by
      rw [atR]
      exact continuousAt_cpow_const p
    have cU : ContinuousAt U 0 := ((continuousAt_id (x := (0 : ℂ))).pow 2).add (cS.comp hR)
    have hx := hR (Complex.isOpen_slitPlane.mem_nhds (atR ▸ p))
    have hu := cU (Complex.isOpen_slitPlane.mem_nhds (atU ▸ p))
    have hv : ∀ᶠ x : ℂ in 𝓝 0, 1 + x ≠ 0 := by
      have h : ContinuousAt (fun x : ℂ => 1 + x) 0 := by fun_prop
      exact h.eventually_ne (by norm_num)
    filter_upwards [hx, hu, hv] with x hx hu hv
    read_nested_quartic
    simp only [one_mul, (PowerDerivativeLaws.complexWithHeads E).pow_two]
    have hn : ComplexFunctions.sqrt (R x) ≠ 0 := by
      intro e
      have H := re_sqrt_pos_of_mem_slitPlane hx
      rw [e, Complex.zero_re] at H
      exact lt_irrefl _ H
    have h4 : (∃ n, (𝕀 E).toInt? 4 = some n ∧ (n < 0 → x ≠ 0)) ∨ (𝕡 E).powDefined x 4 :=
      .inl ⟨4, by simp, by omega⟩
    exact ⟨⟨.inr ⟨hv, 1, by simp⟩, ⟨.inl ⟨2, by simp, by omega⟩, h4, .inl hx⟩, .inl hu⟩,
      ⟨h4, .inl hx⟩, .inl ⟨-1, by simp, fun _ => hn⟩⟩

end OSR.Rubi
