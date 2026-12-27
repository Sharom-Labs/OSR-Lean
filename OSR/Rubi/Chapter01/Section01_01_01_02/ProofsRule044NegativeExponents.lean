module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules044To049AndVersion4_16Rules030To031
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRules044To049AndVersion4_16Rule031InClosedForm
import OSR.Toolkit.BinomialClosedFormsOffCut
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.Hypergeometric2F1Range
import OSR.Toolkit.LawsWithHeads

/-!
# `(b x)^m (c + d x)^n` for negative integers `n`

The closed form with `₂F₁` holds for every integer `n` off the cut `1 + d x/c ≤ 0` of the hypergeometric function, where the result has no value for negative `n`.
It holds without an exception if `m` is not an integer and `d/(b c) ≥ 0`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The printed result holds for every integer `n` wherever `1 + d x/c` is off the cut of the hypergeometric function, `(-∞, 0]`. -/
def rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm with
  id := rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm.id ++ "AwayFromBranchCuts"
  conditions := [.or (.int (.var "n")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0))]
  offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1)))))]
  description := "RUBI 1.1.1.2 #26 for every integer n, off the cut of the hypergeometric function" }

/-- The heads `rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- The rule at a point where the listed expression `1 + d x/c` is off the cut, over ℝ and over ℂ. -/
theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts_at_point (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (env : String → 𝕜) (hcs : ∀ c ∈ rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.body)
    (ho : ∀ᶠ v in 𝓝 t, ∀ e ∈ rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.offCutReal, Off (1 - evalWithPowers I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.result)
        (evalWithPowers I P (Function.update env "x" t) rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.body) t := by
  simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
    I.toInt?_eq, K.pow_neg_one] at hcs hF ho ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨h1, h0, hB⟩ := hcs
  have hB' := H.not_isNonpositiveInteger_of_ne_intCast_or_pos hB
  have hm : m + 1 ≠ 0 := Hypergeometric2F1DerivativeLaws.ne_zero_of_not_isNonpositiveInteger hB'
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have hb : b ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  refine ⟨⟨⟨⟨(H.pow_eq_mul_pow_inv_mul_of_int_or_pos K A h0 h1 p2).1, hF1.mono fun v hv => K.defined_add_one hv⟩,
    .inl ⟨hb, hm⟩⟩, .inl h0, ho.mono fun v hv => .inl ⟨by ring, hB', .inl hv⟩⟩, ?_⟩
  have h := (H.hasDerivAt_binomial_power_antiderivative_of_off K A (w := fun v => v) (y := fun v => P.pow (b * v) (m + 1)) (ρ := t⁻¹)
    (c := m + 2) h0 h1 hB' (by ring) p2 ho.self_of_nhds ((hasDerivAt_id' t).congr_deriv (by field_simp))
    ((K.hasDerivAt_const_mul_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp))).mul_const
      ((m + 1)⁻¹ * b⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [K.pow_add_one m u0]
  field_simp


/-- For a negative integer exponent the result has no value on the cut, so no point is left out without need. -/
theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts_result_undefined_on_cut [CharZero 𝕜] (K : PowerDerivativeLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (env : String → 𝕜) (k : ℕ) (hk : env "n" = -((k : 𝕜) + 1)) (hz : ∀ e ∈ rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.offCutReal, ¬Off (1 - evalWithPowers I P env e)) :
    ¬DefinedWithPowers I P env rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.result := by
  simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.dom, K.pow_neg_one,
    hk] at hz ⊢
  intros
  rw [show env "m" + 2 = env "m" + 1 + 1 by ring]
  exact not_hypergeometric2F1Domain_of_not_off k hz

/-- Over ℝ some open interval is left. -/
theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts_leaves_a_point (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.conditions rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.body rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.offCutReal := by
  intro env hcs ⟨t, hF⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have L := (PowerOffCutLaws.real E).scale
  have ht := hF.self_of_nhds
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real]
  simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs ht ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨h1, h0, -⟩ := hcs
  obtain ⟨p1, -⟩ := ht
  obtain ⟨s, hs⟩ := real_binomial_off_cut_leaves_a_point E (b := d) h0 one_ne_zero h1
    (by exact_mod_cast K.int_defined t 1 (right_ne_zero_of_mul (K.ne_zero _ _ p1)))
  simp only [Real.rpow_one] at hs
  refine ⟨s, ⟨hs.mono fun x ⟨⟨σ, h2, h3⟩, _⟩ => ?_, hs.mono fun x h => h.2.2.1⟩, .inl h0, hs.mono fun x h => h.2.2.2⟩
  rw [show b * x = σ * (b * t) by rw [h3]; ring]
  exact L _ _ _ h2 p1


/-- Over ℂ the points left out contain no open region. -/
theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.conditions rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.body rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  obtain rfl := List.mem_singleton.1 he
  simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨-, h0, -⟩ := hcs
  refine ⟨.inl h0, ?_⟩
  by_cases hd : d = 0
  · exact .inr (.of_forall fun v => by simp [hd])
  · exact .inl (((HasNonzeroDerivativeNear.var t).const_mul (mul_ne_zero (inv_ne_zero h0) hd)).const_add 1 |>.congr fun v => by ring)


/-- Instance: `b = c = d = 1`, `m = 1/2`, `n = -2`, at `x = 1`. -/
theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts_holds_real : rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_off_cut_of_point rfl rfl (by simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts]) hypergeometric2F1_allHeadsHaveMeaning_real rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts_leaves_a_point
    fun E hE env hcs t hF ho => rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts_at_point (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.heads]) hE) env hcs t hF
      (ho.mono fun _ h e he => sub_lt_self 1 (h e he).2)

/-- Instance: `b = c = d = 1`, `m = 1/2`, `n = -2`, at `x = 1`. -/
theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts_holds_complex : rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_off_cut_of_point rfl rfl (by simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts]) hypergeometric2F1_allHeadsHaveMeaning_complex rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts_thin
    fun E hE env hcs t hF ho => rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts_at_point (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts.heads]) hE) env hcs t hF
      (ho.mono fun _ h e he => by rw [sub_sub_cancel]; exact (h e he).2)

/-- The printed result also holds for a negative integer `n` if `m` is not an integer and `d/(b c) ≥ 0`: the argument `-d x/c` stays below 1. -/
def rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne : CalculusRule := { rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm with
  id := rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm.id ++ "ArgumentBelowOne"
  conditions := [.or (.int (.var "n")) (.gt (.var "c") (.int 0)),
    .or (.or (.nint (.var "n")) (.ge (.var "n") (.int 0))) (.or (.nint (.var "m")) (.eq (.var "d") (.int 0))),
    .or (.or (.nint (.var "n")) (.ge (.var "n") (.int 0))) (.ge (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0)),
    .ne (.var "c") (.int 0),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0))]
  description := "RUBI 1.1.1.2 #26 also for a negative integer n if m is not an integer and d/(b c) >= 0" }

/-- The heads `rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne` uses, with their registered meanings. -/
def rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- Instance: `b = 1`, `c = 2`, `d = 5/3`, `m = 1/2`, `n = -4`, at `x = 1`. -/
theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne_holds_real : rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne.heads .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have A := PowerAlgebraLaws.real_with_heads E
  have H := Hypergeometric2F1DerivativeLaws.real (l := rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne.heads) (by simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne.heads]) hE
  simp only [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne, List.forall_mem_cons] at hcs
  by_cases h : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.or (.nint (.var "n")) (.ge (.var "n") (.int 0)))
  · refine rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm_holds_of_laws K A H env ?_ t hF
    simp only [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, List.forall_mem_cons]
    exact ⟨hcs.1, h, hcs.2.2.2.1, hcs.2.2.2.2.1, by simp⟩
  · refine rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts_at_point K A H env ?_ t hF (hF.mono fun v hv e he => ?_)
    · simp only [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts, List.forall_mem_cons]
      exact ⟨hcs.1, hcs.2.2.2.1, hcs.2.2.2.2.1, by simp⟩
    obtain ⟨-, h1, h2, -⟩ := hcs
    replace h1 := h1.resolve_left h
    replace h2 := h2.resolve_left h
    obtain rfl := List.mem_singleton.1 he
    refine sub_lt_self 1 ?_
    simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hv h1 h2 ⊢
    generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
    have h3 : 0 ≤ d * (b * c)⁻¹ := h2.2.elim (fun h : 0 < _ => by simpa using h.le) (fun h => by rcases h with rfl | h | h <;> simp [*])
    have b0 : b ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hv.1)
    rcases h1 with h1 | rfl
    · have h4 : 0 < b * v := hv.1.resolve_right fun h => h.2.elim h1
      have e : d * v * c⁻¹ = d * (b * c)⁻¹ * (b * v) := by rw [mul_inv]; field_simp
      rw [e]
      linarith [mul_nonneg h3 h4.le]
    · simp

/-- Instance: `b = 1`, `c = 2`, `d = 5/3`, `m = 1/2`, `n = -4`, at `x = 1`. -/
theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne_holds_complex : rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have H := Hypergeometric2F1DerivativeLaws.complex (l := rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne.heads) (by simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne.heads]) hE
  simp only [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne, List.forall_mem_cons] at hcs
  by_cases h : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env (.or (.nint (.var "n")) (.ge (.var "n") (.int 0)))
  · refine rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm_holds_of_laws K A H env ?_ t hF
    simp only [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, List.forall_mem_cons]
    exact ⟨hcs.1, h, hcs.2.2.2.1, hcs.2.2.2.2.1, by simp⟩
  · refine rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts_at_point K A H env ?_ t hF (hF.mono fun v hv e he => ?_)
    · simp only [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormAwayFromBranchCuts, List.forall_mem_cons]
      exact ⟨hcs.1, hcs.2.2.2.1, hcs.2.2.2.2.1, by simp⟩
    obtain ⟨-, h1, h2, -⟩ := hcs
    replace h1 := h1.resolve_left h
    replace h2 := h2.resolve_left h
    obtain rfl := List.mem_singleton.1 he
    change 1 - (1 - _) ∈ Complex.slitPlane
    rw [sub_sub_cancel]
    simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormArgumentBelowOne, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hv h1 h2 ⊢
    generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
    have b0 : b ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hv.1)
    rcases h1 with h1 | rfl
    · have h4 : b * v ∈ Complex.slitPlane := hv.1.resolve_right fun h => h.2.elim h1
      have e : d * v * c⁻¹ = d * (b * c)⁻¹ * (b * v) := by rw [mul_inv]; field_simp
      rw [e]
      rcases h2.2 with h3 | h3
      · rw [← sub_neg_eq_add]
        exact one_sub_neg_mul_mem_slitPlane (by
          rw [mul_inv_rev]
          simpa [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, and_comm] using h3) h4
      · rw [show d * (b * c)⁻¹ = 0 by rcases h3 with rfl | h | h <;> simp [*]]
        simp
    · simp

end OSR.Rubi
