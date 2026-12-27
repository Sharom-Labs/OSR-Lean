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
# `(a + b x)^m (c + d x)^n` for negative integers `n`

The closed form with `₂F₁` holds for every integer `n` off the cut `1 + d (a + b x)/(b c - a d) ≤ 0` of the hypergeometric function, where the result has no value for negative `n`.
It holds without an exception if `m` is not an integer and `d/(b c - a d) ≥ 0`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The printed result holds for every integer `n` wherever `1 + d (a + b x)/(b c - a d)` is off the cut of the hypergeometric function, `(-∞, 0]`. -/
def rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_02Rule049TwoLinearPowersClosedForm with
  id := rubi01_01_01_02Rule049TwoLinearPowersClosedForm.id ++ "AwayFromBranchCuts"
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0))]
  offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))]
  description := "RUBI 4.17.3.0 1.1.1.2 #49 for every integer n, off the cut of the hypergeometric function" }

/-- The heads `rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- The rule at a point where the listed expression `1 + d (a + b x)/(b c - a d)` is off the cut, over ℝ and over ℂ. -/
theorem rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_at_point (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (env : String → 𝕜) (hcs : ∀ c ∈ rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.body)
    (ho : ∀ᶠ v in 𝓝 t, ∀ e ∈ rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.offCutReal, Off (1 - evalWithPowers I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.result)
        (evalWithPowers I P (Function.update env "x" t) rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.body) t := by
  simp [rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts, rubi01_01_01_02Rule049TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
    I.toInt?_eq, K.pow_neg_one] at hcs hF ho ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨h1, hb, hD, hB⟩ := hcs
  have hB' := H.not_isNonpositiveInteger_of_ne_intCast_or_pos hB
  have hm1 : m + 1 ≠ 0 := Hypergeometric2F1DerivativeLaws.ne_zero_of_not_isNonpositiveInteger hB'
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  obtain ⟨d1, n1, e1⟩ := H.pow_one_sub_eq_mul_pow_of_int_or_pos K A (z := -(d * (a + b * t) * (b * c + -(a * d))⁻¹)) (mul_ne_zero hb (inv_ne_zero hD))
    (h1.imp_right (·.2)) hF2.self_of_nhds (by linear_combination -(mul_inv_cancel₀ hD))
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, ⟨.inl hD, d1⟩, .inl ⟨⟨hb, hm1⟩, n1⟩⟩, .inl hD,
    ho.mono fun v hv => .inl ⟨by ring, hB', .inl hv⟩⟩, ?_⟩
  obtain ⟨F', h5, h6⟩ := H.deriv (-n) (m + 1) _ hB' (.inl ho.self_of_nhds)
  have hz : HasDerivAt (fun v => -(d * (a + b * v) * (b * c + -(a * d))⁻¹)) (-(d * b * (b * c + -(a * d))⁻¹)) t :=
    ((((((hasDerivAt_id' t).const_mul b).const_add a).const_mul d).mul_const (b * c + -(a * d))⁻¹).fun_neg).congr_deriv (by ring)
  have hy := K.hasDerivAt_affine_pow_div (K.defined_add_one p1)
  rw [show m + 2 = m + 1 + 1 by ring]
  refine ((hy.mul_const _).fun_mul (h5.comp t hz)).congr_deriv ?_
  rw [neg_neg, e1] at h6
  rw [K.pow_add_one m u0]
  simp only [Function.comp]
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = L at *
  generalize P.pow (c + d * t) n = X at *
  generalize P.pow (a + b * t) m = Y at *
  generalize F (-n) (m + 1) (m + 1 + 1) (-(d * (a + b * t) * (b * c + -(a * d))⁻¹)) = Q at *
  generalize (b * c + -(a * d))⁻¹ = R at *
  have h7 : Y * X = L⁻¹ * (m + 1)⁻¹ * b⁻¹ * (b * Y * ((m + 1) * (L * X))) := by field_simp
  rw [h7, ← h6]
  field_simp
  ring


/-- For a negative integer exponent the result has no value on the cut, so no point is left out without need. -/
theorem rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_result_undefined_on_cut [CharZero 𝕜] (K : PowerDerivativeLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (env : String → 𝕜) (k : ℕ) (hk : env "n" = -((k : 𝕜) + 1)) (hz : ∀ e ∈ rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.offCutReal, ¬Off (1 - evalWithPowers I P env e)) :
    ¬DefinedWithPowers I P env rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.result := by
  simp [rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts, rubi01_01_01_02Rule049TwoLinearPowersClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.dom, K.pow_neg_one,
    hk] at hz ⊢
  intros
  rw [show env "m" + 2 = env "m" + 1 + 1 by ring]
  exact not_hypergeometric2F1Domain_of_not_off k hz

/-- Over ℝ some open interval is left. -/
theorem rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_leaves_a_point (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.conditions rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.body rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.offCutReal := by
  intro env hcs ⟨t, hF⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have L := (PowerOffCutLaws.real E).scale
  have ht := hF.self_of_nhds
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real]
  simp [rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts, rubi01_01_01_02Rule049TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs ht ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨h1, hb, hD, -⟩ := hcs
  obtain ⟨p1, -⟩ := ht
  obtain ⟨s, hs⟩ := exists_affine_scaled_and_small hb (K.ne_zero _ _ p1) (d * (b * c + -(a * d))⁻¹) 0
  have hs' : ∀ᶠ x in 𝓝 s, (PowerExtension.realWithHeads E).powDefined (a + b * x) m ∧ (PowerExtension.realWithHeads E).powDefined (c + d * x) n ∧
      0 < 1 + d * (a + b * x) * (b * c + -(a * d))⁻¹ := by
    refine hs.mono fun x ⟨⟨σ, h3, h4⟩, h5, _⟩ => ?_
    have h7 : 0 < 1 + d * (a + b * x) * (b * c + -(a * d))⁻¹ := by linear_combination h5
    refine ⟨h4 ▸ L _ _ _ h3 p1, ?_, h7⟩
    rw [show 1 + d * (a + b * x) * (b * c + -(a * d))⁻¹ = b * (b * c + -(a * d))⁻¹ * (c + d * x) by linear_combination -(mul_inv_cancel₀ hD)] at h7
    exact h1.elim (fun h => .inr ⟨right_ne_zero_of_mul h7.ne', h⟩) fun h => .inl ((mul_pos_iff_of_pos_left h.2).1 h7)
  exact ⟨s, ⟨hs'.mono fun x h => h.1, hs'.mono fun x h => h.2.1⟩, .inl hD, hs'.mono fun x h => h.2.2⟩


/-- Over ℂ the points left out contain no open region. -/
theorem rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.conditions rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.body rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  obtain rfl := List.mem_singleton.1 he
  simp [rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts, rubi01_01_01_02Rule049TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨-, hb, hD, -⟩ := hcs
  refine ⟨.inl hD, ?_⟩
  by_cases hd : d = 0
  · exact .inr (.of_forall fun v => by simp [hd])
  · exact .inl (((HasNonzeroDerivativeNear.var t).const_mul (mul_ne_zero (mul_ne_zero hd (inv_ne_zero hD)) hb)).const_add (1 + d * a * (b * c + -(a * d))⁻¹)
      |>.congr fun v => by ring)


/-- Instance: `a = 0`, `b = c = d = 1`, `m = 1/2`, `n = -1`, at `x = 1`. -/
theorem rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_holds_real : rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_off_cut_of_point rfl rfl (by simp [rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts]) hypergeometric2F1_allHeadsHaveMeaning_real rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_leaves_a_point
    fun E hE env hcs t hF ho => rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_at_point (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.heads]) hE) env hcs t hF
      (ho.mono fun _ h e he => sub_lt_self 1 (h e he).2)

/-- Instance: `a = 0`, `b = c = d = 1`, `m = 1/2`, `n = -1`, at `x = 1`. -/
theorem rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_holds_off_all_cuts : rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.HoldsOffAllCutsWithHeads rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.heads .complex :=
  holdsOffAllCutsWithHeads_complex_off_cut_of_point rfl rfl (by simp [rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts]) hypergeometric2F1_allHeadsHaveMeaning_complex rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_thin
    fun E hE env hcs t hF ho => rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_at_point (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.heads]) hE) env hcs t hF
      (ho.mono fun _ h e he => by rw [sub_sub_cancel]; exact (h e he).2)

theorem rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_holds_complex : rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_holds_off_all_cuts

/-- The printed result holds for every integer `n` wherever `1 + d (a + b x)/(b c - a d)` is off the cut of the hypergeometric function, `(-∞, 0]`. -/
def rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm with
  id := rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm.id ++ "AwayFromBranchCuts"
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0))]
  offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))]
  description := "RUBI 1.1.1.2 #31 for every integer n, off the cut of the hypergeometric function" }

/-- The heads `rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- Instance: `a = 0`, `b = c = d = 1`, `m = 1/2`, `n = -1`, at `x = 1`. -/
theorem rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormAwayFromBranchCuts_holds_real : rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormAwayFromBranchCuts.heads .real :=
  rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_holds_real

/-- Instance: `a = 0`, `b = c = d = 1`, `m = 1/2`, `n = -1`, at `x = 1`. -/
theorem rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormAwayFromBranchCuts_holds_complex : rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_holds_off_all_cuts

/-- The printed result also holds for a negative integer `n` if `m` is not an integer and `d/(b c - a d) ≥ 0`: the argument `-d (a + b x)/(b c - a d)`
stays below 1. -/
def rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne : CalculusRule := { rubi01_01_01_02Rule049TwoLinearPowersClosedForm with
  id := rubi01_01_01_02Rule049TwoLinearPowersClosedForm.id ++ "ArgumentBelowOne"
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.or (.nint (.var "n")) (.ge (.var "n") (.int 0))) (.or (.nint (.var "m")) (.eq (.var "d") (.int 0))),
    .or (.or (.nint (.var "n")) (.ge (.var "n") (.int 0))) (.ge (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0))]
  description := "RUBI 4.17.3.0 1.1.1.2 #49 also for a negative integer n if m is not an integer and d/(b c - a d) >= 0" }

/-- The heads `rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne` uses, with their registered meanings. -/
def rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- `rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne` over a field where `r w` stays off the cut for `r ≥ 0` and a base `w` of a power. -/
theorem rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (h0 : Off 0) (hr : ∀ r w q : 𝕜, I.lt 0 r → (∀ k : ℤ, ¬q = k) → P.powDefined w q → Off (-(r * w))) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne.conditions rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne.body rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne.result := by
  intro env hcs t hF
  simp only [rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne, List.forall_mem_cons] at hcs
  by_cases h : ConditionHoldsWithPowers I P env (.or (.nint (.var "n")) (.ge (.var "n") (.int 0)))
  · refine rubi01_01_01_02Rule049TwoLinearPowersClosedForm_holds_of_laws K A H env ?_ t hF
    simp only [rubi01_01_01_02Rule049TwoLinearPowersClosedForm, List.forall_mem_cons]
    exact ⟨hcs.1, h, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1, by simp⟩
  · refine rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts_at_point K A H env ?_ t hF (hF.mono fun v hv e he => ?_)
    · simp only [rubi01_01_01_02Rule049TwoLinearPowersClosedFormAwayFromBranchCuts, List.forall_mem_cons]
      exact ⟨hcs.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1, by simp⟩
    obtain ⟨-, h1, h2, -, hD, -⟩ := hcs
    replace h1 := h1.resolve_left h
    replace h2 := h2.resolve_left h
    obtain rfl := List.mem_singleton.1 he
    simp [rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne, rubi01_01_01_02Rule049TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, I.toInt?_eq, K.pow_neg_one] at hv h1 h2 hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
    rw [show d * (a + b * v) * (b * c + -(a * d))⁻¹ = d * (b * c + -(a * d))⁻¹ * (a + b * v) by ring]
    rcases h1 with h1 | rfl
    · rcases h2.2 with h2 | rfl | h2
      · exact hr _ _ m h2 h1 hv.1
      · simpa using h0
      · exact absurd h2 hD
    · simpa using h0

/-- Instance: `a = 0`, `b = c = d = 1`, `m = 1/2`, `n = -1`, at `x = 1`. -/
theorem rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne_holds_real : rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne.heads .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne.heads]) hE) one_pos fun r w q h1 h2 h3 => by
      have h4 : 0 < r := h1
      linarith [mul_pos h4 (h3.resolve_right fun h => h.2.elim h2)]⟩

/-- Instance: `a = 0`, `b = c = d = 1`, `m = 1/2`, `n = -1`, at `x = 1`. -/
theorem rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne_holds_off_all_cuts : rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne.HoldsOffAllCutsWithHeads rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne.heads .complex :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne.heads]) hE) (by simp) fun r w q h1 h2 h3 =>
      one_sub_neg_mul_mem_slitPlane (by simpa [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, and_comm] using h1)
        (h3.resolve_right fun h => h.2.elim h2)⟩

theorem rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne_holds_complex : rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne.heads .complex := .of_off_all_cuts (by decide) rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne_holds_off_all_cuts

/-- The printed result also holds for a negative integer `n` if `m` is not an integer and `d/(b c - a d) ≥ 0`: the argument `-d (a + b x)/(b c - a d)`
stays below 1. -/
def rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormArgumentBelowOne : CalculusRule := { rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm with
  id := rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedForm.id ++ "ArgumentBelowOne"
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.or (.nint (.var "n")) (.ge (.var "n") (.int 0))) (.or (.nint (.var "m")) (.eq (.var "d") (.int 0))),
    .or (.or (.nint (.var "n")) (.ge (.var "n") (.int 0))) (.ge (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0))]
  description := "RUBI 1.1.1.2 #31 also for a negative integer n if m is not an integer and d/(b c - a d) >= 0" }

/-- The heads `rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormArgumentBelowOne` uses, with their registered meanings. -/
def rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormArgumentBelowOne.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- Instance: `a = 0`, `b = c = d = 1`, `m = 1/2`, `n = -1`, at `x = 1`. -/
theorem rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormArgumentBelowOne_holds_real : rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormArgumentBelowOne.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormArgumentBelowOne.heads .real :=
  rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne_holds_real

/-- Instance: `a = 0`, `b = c = d = 1`, `m = 1/2`, `n = -1`, at `x = 1`. -/
theorem rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormArgumentBelowOne_holds_complex : rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormArgumentBelowOne.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule031TwoLinearPowersClosedFormArgumentBelowOne.heads .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule049TwoLinearPowersClosedFormArgumentBelowOne_holds_off_all_cuts

end OSR.Rubi
