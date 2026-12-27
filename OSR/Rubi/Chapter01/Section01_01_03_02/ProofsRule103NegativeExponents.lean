module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRule103
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRule103XPowerTimesBinomialPowerClosedForm
import OSR.Toolkit.BinomialClosedFormsOffCut
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.Hypergeometric2F1Range
import OSR.Toolkit.LawsWithHeads

/-!
# `(c x)^m (a + b xⁿ)^p` for negative integers `p`

The closed form with `₂F₁` holds for every integer `p` off the cut `1 + b xⁿ/a ≤ 0` of the hypergeometric function, where the result has no value for negative `p`.
Over ℝ it holds without an exception if `b xⁿ/a ≥ 0` wherever the integrand has a value.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The printed result holds for every integer `p` wherever `1 + b x^n/a` is off the cut of the hypergeometric function, `(-∞, 0]`. -/
def rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm with
  id := rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm.id ++ "AwayFromBranchCuts"
  conditions := [.or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .ne (.var "a") (.int 0),
    .or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0)),
    .ne (.var "n") (.int 0)]
  offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1)))))]
  description := "RUBI 1.1.3.2 #80 for every integer p, off the cut of the hypergeometric function" }

/-- The heads `rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- The rule at a point where the listed expression `1 + b x^n/a` is off the cut, over ℝ and over ℂ. -/
theorem rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts_at_point (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (env : String → 𝕜) (hcs : ∀ c ∈ rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.body)
    (ho : ∀ᶠ v in 𝓝 t, ∀ e ∈ rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.offCutReal, Off (1 - evalWithPowers I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.result)
        (evalWithPowers I P (Function.update env "x" t) rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.body) t := by
  simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts, rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
    I.toInt?_eq, K.pow_neg_one] at hcs hF ho ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨h1, h0, hB, hn⟩ := hcs
  have hB' := H.not_isNonpositiveInteger_of_ne_intCast_or_pos (hB.imp (·.2) (·.2))
  have hm : m + 1 ≠ 0 := left_ne_zero_of_mul (Hypergeometric2F1DerivativeLaws.ne_zero_of_not_isNonpositiveInteger hB')
  obtain ⟨hF1, hF3, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have p3 := hF3.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have hc : c ≠ 0 := left_ne_zero_of_mul u0
  have t0 := K.ne_zero _ _ p3
  refine ⟨⟨⟨⟨(H.pow_eq_mul_pow_inv_mul_of_int_or_pos K A h0 h1 p2).1, hF1.mono fun v hv => K.defined_add_one hv⟩,
    .inl ⟨hc, hm⟩⟩, ⟨.inl hn, hF3, .inl h0⟩, ho.mono fun v hv => .inl ⟨rfl, hB', .inl hv⟩⟩, ?_⟩
  have h := (H.hasDerivAt_binomial_power_antiderivative_of_off K A (w := fun v => P.pow v n) (y := fun v => P.pow (c * v) (m + 1))
    (ρ := n * t⁻¹) h0 h1 hB' rfl p2 ho.self_of_nhds ((K.hasDerivAt_pow_div p3).congr_deriv (by ring))
    ((K.hasDerivAt_const_mul_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp))).mul_const
      ((m + 1)⁻¹ * c⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [K.pow_add_one m u0]
  field_simp


/-- For a negative integer exponent the result has no value on the cut, so no point is left out without need. -/
theorem rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts_result_undefined_on_cut [CharZero 𝕜] (K : PowerDerivativeLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (env : String → 𝕜) (k : ℕ) (hk : env "p" = -((k : 𝕜) + 1)) (hz : ∀ e ∈ rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.offCutReal, ¬Off (1 - evalWithPowers I P env e)) :
    ¬DefinedWithPowers I P env rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.result := by
  simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts, rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.dom, K.pow_neg_one,
    hk] at hz ⊢
  intros
  exact not_hypergeometric2F1Domain_of_not_off k hz

/-- Over ℝ some open interval is left. -/
theorem rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts_leaves_a_point (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.conditions rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.body rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.offCutReal := by
  intro env hcs ⟨t, hF⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have L := (PowerOffCutLaws.real E).scale
  have ht := hF.self_of_nhds
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real]
  simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts, rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs ht ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨h1, h0, -, hn⟩ := hcs
  obtain ⟨p1, p3, -⟩ := ht
  obtain ⟨s, hs⟩ := real_binomial_off_cut_leaves_a_point E (b := b) h0 hn h1 p3
  refine ⟨s, ⟨hs.mono fun x ⟨⟨σ, h2, h3⟩, _⟩ => ?_, hs.mono fun x h => h.2.1, hs.mono fun x h => h.2.2.1⟩,
    ⟨hs.mono fun x h => h.2.1, .inl h0⟩, hs.mono fun x h => h.2.2.2⟩
  rw [show c * x = σ * (c * t) by rw [h3]; ring]
  exact L _ _ _ h2 p1


/-- Over ℂ the points left out contain no open region. -/
theorem rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.conditions rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.body rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  obtain rfl := List.mem_singleton.1 he
  simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts, rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨-, h0, -, hn⟩ := hcs
  obtain ⟨-, hF3, -⟩ := hF
  refine ⟨⟨hF3, .inl h0⟩, ?_⟩
  by_cases hb : b = 0
  · exact .inr (.of_forall fun v => by simp [hb])
  · refine .inl ?_
    have h2 : HasNonzeroDerivativeNear t fun v => (PowerExtension.complexWithHeads E).pow v n :=
      (HasNonzeroDerivativeNear.var t).pow hn hF3
    exact ((h2.const_mul (mul_ne_zero (inv_ne_zero h0) hb)).const_add 1).congr fun v => by ring


/-- Instance: `a = b = c = 1`, `m = 1/2`, `n = 2`, `p = -2`, at `x = 1`. -/
theorem rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts_holds_real : rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.heads .real :=
  holdsForAllExponentsWithHeads_real_off_cut_of_point rfl rfl (by simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts]) hypergeometric2F1_allHeadsHaveMeaning_real rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts_leaves_a_point
    fun E hE env hcs t hF ho => rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts_at_point (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.heads]) hE) env hcs t hF
      (ho.mono fun _ h e he => sub_lt_self 1 (h e he).2)

/-- Instance: `a = b = c = 1`, `m = 1/2`, `n = 2`, `p = -2`, at `x = 1`. -/
theorem rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts_holds_complex : rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.heads .complex :=
  holdsForAllExponentsWithHeads_complex_off_cut_of_point rfl rfl (by simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts]) hypergeometric2F1_allHeadsHaveMeaning_complex rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts_thin
    fun E hE env hcs t hF ho => rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts_at_point (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.heads]) hE) env hcs t hF
      (ho.mono fun _ h e he => by rw [sub_sub_cancel]; exact (h e he).2)

/-- The printed result also holds over ℝ for a negative integer `p` if the argument `-b x^n/a` stays below 1. -/
def rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne : CalculusRule := { rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm with
  id := rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm.id ++ "ArgumentBelowOne"
  conditions := [.or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.or (.nint (.var "p")) (.ge (.var "p") (.int 0))) (.or (.nint (.var "n")) (.ge (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.pow (.var "a") (.int (-1)))) (.int 0))),
    .or (.or (.nint (.var "p")) (.ge (.var "p") (.int 0))) (.or (.int (.var "n")) (.ge (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0))),
    .or (.or (.nint (.var "p")) (.ge (.var "p") (.int 0))) (.or (.or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.or (.nint (.var "m")) (.eq (.var "b") (.int 0)))),
    .ne (.var "a") (.int 0),
    .or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0)),
    .ne (.var "n") (.int 0)]
  description := "RUBI 1.1.3.2 #80 also for a negative integer p if b x^n/a >= 0 wherever the integrand has a value" }

/-- The heads `rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne` uses, with their registered meanings. -/
def rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- Instance: `a = b = c = 1`, `m = 1/2`, `n = 3`, `p = -2`, at `x = 1`. -/
theorem rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne_holds_real : rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne.heads .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have A := PowerAlgebraLaws.real_with_heads E
  have H := Hypergeometric2F1DerivativeLaws.real (l := rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne.heads) (by simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne.heads]) hE
  simp only [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne, List.forall_mem_cons] at hcs
  by_cases h : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.or (.nint (.var "p")) (.ge (.var "p") (.int 0)))
  · refine rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm_holds_of_laws K A H env ?_ t hF
    simp only [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm, List.forall_mem_cons]
    exact ⟨hcs.1, h, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1, hcs.2.2.2.2.2.2.1, by simp⟩
  · refine rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts_at_point K A H env ?_ t hF (hF.mono fun v hv e he => ?_)
    · simp only [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts, List.forall_mem_cons]
      exact ⟨hcs.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1, hcs.2.2.2.2.2.2.1, by simp⟩
    obtain ⟨-, h1, h2, h3, -⟩ := hcs
    replace h1 := h1.resolve_left h
    replace h2 := h2.resolve_left h
    replace h3 := h3.resolve_left h
    obtain rfl := List.mem_singleton.1 he
    refine sub_lt_self 1 ?_
    simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne, rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hv h1 h2 h3 ⊢
    generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
    change 0 < 1 + b * v ^ n * a⁻¹
    obtain ⟨p1, p2, -⟩ := hv
    have u0 := K.ne_zero _ _ p1
    have c0 : c ≠ 0 := left_ne_zero_of_mul u0
    have key : ∀ r s : ℝ, 0 ≤ b * r * a⁻¹ → 0 < s → v ^ n = r * s → 0 < 1 + b * v ^ n * a⁻¹ := fun r s h4 h5 h6 => by
      rw [h6]
      linarith [mul_nonneg h4 h5.le, show b * (r * s) * a⁻¹ = b * r * a⁻¹ * s by ring]
    by_cases hn : ∃ k : ℤ, n = k
    · obtain ⟨k, rfl⟩ := hn
      have h4 : 0 ≤ b * c ^ k * a⁻¹ := by
        have h5 := (h1.resolve_left fun h => h k rfl).2
        have h6 : 0 ≤ b * c ^ (k : ℝ) * a⁻¹ := h5.elim (fun h : 0 < b * c ^ (k : ℝ) * a⁻¹ => h.le) fun h => by
          rcases h with (h | h) | h
          · simp [h]
          · simp [show c ^ (k : ℝ) = 0 from h]
          · simp [h]
        rwa [Real.rpow_intCast] at h6
      rcases h3 with h3 | h3 | rfl
      · obtain ⟨j, hj⟩ := h3.resolve_left fun h => h k rfl
        have e : k = j + j := by
          have : (k : ℝ) = ((j + j : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        refine key (c ^ k) ((v * c⁻¹) ^ k) h4 (Even.zpow_pos ⟨j, e⟩ (mul_ne_zero (right_ne_zero_of_mul u0) (inv_ne_zero c0))) ?_
        rw [Real.rpow_intCast, ← mul_zpow]
        congr 1
        field_simp
      · have h5 : 0 < c * v := p1.resolve_right fun h => h.2.elim h3
        refine key (c ^ k) ((c * v * (c ^ 2)⁻¹) ^ k) h4 (zpow_pos (mul_pos h5 (inv_pos.2 (by positivity))) k) ?_
        rw [Real.rpow_intCast, ← mul_zpow]
        congr 1
        field_simp
      · simp
    · have h4 : 0 ≤ b * a⁻¹ := (h2.resolve_left fun ⟨k, h⟩ => hn ⟨k, h⟩).2.elim (fun h : 0 < b * a⁻¹ => h.le) (by rintro (rfl | rfl) <;> simp)
      exact key 1 (v ^ n) (by simpa using h4) (Real.rpow_pos_of_pos (p2.resolve_right fun h => hn h.2) n) (one_mul _).symm

/-- The parameters of the complex counterexample: `m = 0`, `n = 2`, `p = -1`, all others `1`. -/
private def rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOneSample : String → ℂ := fun s => if s = "m" then 0 else if s = "n" then 2 else if s = "p" then -1 else 1

/-- Over ℂ the condition is not enough: at `x = 2 i` the integrand is defined, and the argument `-b x^2/a = 4` of the hypergeometric function is on its cut. -/
theorem rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne_not_holds_complex : ¬rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.complexWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.complex (l := rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne.heads) (by simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne.heads]) hE
  have two : ∀ u : ℂ, u ^ (2 : ℂ) = u ^ 2 := fun u => Complex.cpow_ofNat u 2
  have e2 : (2 * Complex.I) ^ 2 = -4 := by rw [mul_pow, Complex.I_sq]; norm_num
  have half : ∀ k : ℤ, ((2 : ℂ))⁻¹ ≠ k := fun k h => by
    have h1 : ((2 * k : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; rw [← h]; norm_num
    exact absurd (Int.cast_injective h1) (by omega)
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (x := "x") rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOneSample (2 * Complex.I) ?_ ?_ ?_ (h.2 E hE)
  · simp only [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne, List.forall_mem_cons]
    norm_num [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOneSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, Complex.cpow_neg_one, half, intValue?_eq_some_iff]
  · have c1 : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (2 * Complex.I) := by fun_prop
    filter_upwards [c1.eventually_ne (by rw [e2]; norm_num : (1 : ℂ) + (2 * Complex.I) ^ 2 ≠ 0),
      continuousAt_id.eventually_ne (by simp : id (2 * Complex.I) ≠ 0)] with v h1 h2
    have h2 : v ≠ 0 := h2
    simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne, rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm, rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOneSample, DefinedWithPowers, evalWithPowers]
    refine ⟨.inr ⟨h2, 0, by simp⟩, .inr ⟨h2, 2, by simp⟩, .inr ⟨?_, -1, by simp⟩⟩
    change 1 + v ^ (2 : ℂ) ≠ 0
    rwa [two]
  · refine rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts_result_undefined_on_cut K H _ 0 (by simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOneSample]) fun e he => ?_
    obtain rfl := List.mem_singleton.1 he
    simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOneSample, evalWithPowers, PowerExtension.complexWithHeads, two, e2, Complex.mem_slitPlane_iff]

theorem rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne_not_holds_with_principal_values : ¬rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne.HoldsWithPrincipalValuesWithHeads rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.complexWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.complex (l := rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne.heads) (by simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne.heads]) hE
  have two : ∀ u : ℂ, u ^ (2 : ℂ) = u ^ 2 := fun u => Complex.cpow_ofNat u 2
  have e2 : (2 * Complex.I) ^ 2 = -4 := by rw [mul_pow, Complex.I_sq]; norm_num
  have half : ∀ k : ℤ, ((2 : ℂ))⁻¹ ≠ k := fun k h => by
    have h1 : ((2 * k : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; rw [← h]; norm_num
    exact absurd (Int.cast_injective h1) (by omega)
  refine result_defined_at (x := "x") h ⟨rfl, rfl, rfl⟩ hE rfl rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOneSample (by constants_off_cuts [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne, rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOneSample, rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm]) (2 * Complex.I) ?_ ?_ ?_
  · simp only [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne, List.forall_mem_cons]
    norm_num [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOneSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, Complex.cpow_neg_one, half, intValue?_eq_some_iff]
  · have c1 : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (2 * Complex.I) := by fun_prop
    filter_upwards [c1.eventually_ne (by rw [e2]; norm_num : (1 : ℂ) + (2 * Complex.I) ^ 2 ≠ 0),
      continuousAt_id.eventually_ne (by simp : id (2 * Complex.I) ≠ 0)] with v h1 h2
    have h2 : v ≠ 0 := h2
    simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOne, rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm, rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOneSample, DefinedWithPowers, evalWithPowers]
    refine ⟨.inr ⟨h2, 0, by simp⟩, .inr ⟨h2, 2, by simp⟩, .inr ⟨?_, -1, by simp⟩⟩
    change 1 + v ^ (2 : ℂ) ≠ 0
    rwa [two]
  · refine rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts_result_undefined_on_cut K H _ 0 (by simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOneSample]) fun e he => ?_
    obtain rfl := List.mem_singleton.1 he
    simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormArgumentBelowOneSample, evalWithPowers, PowerExtension.complexWithHeads, two, e2, Complex.mem_slitPlane_iff]

end OSR.Rubi
