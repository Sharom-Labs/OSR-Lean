module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules073To078AndVersion4_16Rules061To066
public import OSR.Toolkit.AppellF1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BinomialClosedFormsOffCut
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LawsWithHeads

/-!
# `(a + b x)^m (c + d x)^n (e + f x)^p` for negative integers `n` or `p`

The closed form with the Appell function `F₁` for all exponents holds for every integer `n` and `p` off the cuts `1 + d (a + b x)/(b c - a d) ≤ 0` and
`1 + f (a + b x)/(b e - a f) ≤ 0` of that function. It holds without an exception if `m` is not an integer and `d/(b c - a d)` and `f/(b e - a f)` are not
negative.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The printed result holds for every integer `n` and `p` wherever `1 + d (a + b x)/(b c - a d)` and `1 + f (a + b x)/(b e - a f)` are off the cuts of
the Appell function, `(-∞, 0]`. -/
def rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_03Rule078ThreeLinearPowersClosedForm with
  id := rubi01_01_01_03Rule078ThreeLinearPowersClosedForm.id ++ "AwayFromBranchCuts"
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0)),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
  offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))),
    (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))),
    (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))]
  description := "RUBI 4.17.3.0 1.1.1.3 #78 for every integer n and p, off the cuts of the Appell function" }

/-- The heads `rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.appellF1]

/-- The rule at a point where each argument is off the cut or belongs to an exponent `0, 1, 2, …`, over ℝ and over ℂ. -/
theorem rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts_at_point (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) (env : String → 𝕜) (hcs : ∀ c ∈ rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.body)
    (ho : ∀ᶠ v in 𝓝 t, (Off (1 - evalWithPowers I P (Function.update env "x" v) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))) ∨ IsNonpositiveInteger (-env "n")) ∧
      (Off (1 - evalWithPowers I P (Function.update env "x" v) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))) ∨ IsNonpositiveInteger (-env "p"))) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.result)
        (evalWithPowers I P (Function.update env "x" t) rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.body) t := by
  simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts, rubi01_01_01_03Rule078ThreeLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
    I.toInt?_eq, K.pow_neg_one] at hcs hF ho ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨h1, h3, h5, b0, hC, hD⟩ := hcs
  have l0 : b * (b * c + -(a * d))⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero hC)
  have L0 : b * (b * e + -(a * f))⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero hD)
  have hB : ¬IsNonpositiveInteger (m + 1) := h5.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) (H.pos _)
  have hm1 : m + 1 ≠ 0 := fun h => hB ⟨0, by simpa using h⟩
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  obtain ⟨d₁, n₁, e₁⟩ := H.pow_one_sub_eq_mul_pow_of_int_or_pos K A (z := -(d * (a + b * t) * (b * c + -(a * d))⁻¹)) l0 (h1.imp_right (·.2)) p2
    (by linear_combination -(mul_inv_cancel₀ hC))
  obtain ⟨d₂, n₂, e₂⟩ := H.pow_one_sub_eq_mul_pow_of_int_or_pos K A (z := -(f * (a + b * t) * (b * e + -(a * f))⁻¹)) L0 (h3.imp_right (·.2)) p4
    (by linear_combination -(mul_inv_cancel₀ hD))
  have o₁ := ho.1.imp_left (·.self_of_nhds)
  have o₂ := ho.2.imp_left (·.self_of_nhds)
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, ⟨⟨.inl hC, d₁⟩, .inl hD, d₂⟩, .inl ⟨⟨⟨b0, hm1⟩, n₁⟩, n₂⟩⟩, ⟨.inl hC, .inl hD⟩,
    ((eventually_or_distrib_right.2 ho.1).and (eventually_or_distrib_right.2 ho.2)).mono fun v hv => ⟨by ring, hB, hv.1, hv.2⟩⟩, ?_⟩
  have k : ∀ d D v : 𝕜, -(d * (a + b * v) * D⁻¹) = -(d * D⁻¹) * (a + b * v) := fun d D v => by ring
  simp only [k] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.hasDerivAt_mul_left (b₁ := -n) (b₂ := -p) (w := fun v => a + b * v)
    (y := fun v => P.pow (a + b * v) (m + 1)) (σ := b * (a + b * t)⁻¹ * P.pow (a + b * t) (m + 1))
    hB o₁ o₂ ((K.hasDerivAt_affine_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul b).const_add a) (by field_simp)).mul_const
    ((P.pow (b * (b * e + -(a * f))⁻¹) p)⁻¹ * ((P.pow (b * (b * c + -(a * d))⁻¹) n)⁻¹ * ((m + 1)⁻¹ * b⁻¹)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one m u0]
  generalize P.pow (b * (b * e + -(a * f))⁻¹) p = L at *
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = M at *
  field_simp

/-- Over ℝ some open interval is left. -/
theorem rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts_leaves_a_point (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.conditions rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.body rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.offCutReal := by
  intro env hcs ⟨t, hF⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have L := (PowerOffCutLaws.real E).scale
  have ht := hF.self_of_nhds
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real]
  simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts, rubi01_01_01_03Rule078ThreeLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs ht ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨h1, h2, -, b0, hC, hD⟩ := hcs
  obtain ⟨⟨p1, -⟩, -⟩ := ht
  obtain ⟨s, hs⟩ := exists_affine_scaled_and_small b0 (K.ne_zero _ _ p1) (d * (b * c + -(a * d))⁻¹) (f * (b * e + -(a * f))⁻¹)
  have hs' : ∀ᶠ x in 𝓝 s, (PowerExtension.realWithHeads E).powDefined (a + b * x) m ∧ (PowerExtension.realWithHeads E).powDefined (c + d * x) n ∧
      (PowerExtension.realWithHeads E).powDefined (e + f * x) p ∧ 0 < 1 + d * (a + b * x) * (b * c + -(a * d))⁻¹ ∧
      0 < 1 + f * (a + b * x) * (b * e + -(a * f))⁻¹ := by
    refine hs.mono fun x ⟨⟨σ, h3, h4⟩, h5, h6⟩ => ?_
    have h7 : 0 < 1 + d * (a + b * x) * (b * c + -(a * d))⁻¹ := by linear_combination h5
    have h8 : 0 < 1 + f * (a + b * x) * (b * e + -(a * f))⁻¹ := by linear_combination h6
    refine ⟨h4 ▸ L _ _ _ h3 p1, ?_, ?_, h7, h8⟩
    · have e1 : 1 + d * (a + b * x) * (b * c + -(a * d))⁻¹ = b * (b * c + -(a * d))⁻¹ * (c + d * x) := by
        linear_combination -(mul_inv_cancel₀ hC)
      rw [e1] at h7
      exact h1.elim (fun h => .inr ⟨right_ne_zero_of_mul h7.ne', h⟩) fun h => .inl ((mul_pos_iff_of_pos_left h.2).1 h7)
    · have e1 : 1 + f * (a + b * x) * (b * e + -(a * f))⁻¹ = b * (b * e + -(a * f))⁻¹ * (e + f * x) := by
        linear_combination -(mul_inv_cancel₀ hD)
      rw [e1] at h8
      exact h2.elim (fun h => .inr ⟨right_ne_zero_of_mul h8.ne', h⟩) fun h => .inl ((mul_pos_iff_of_pos_left h.2).1 h8)
  exact ⟨s, ⟨⟨hs'.mono fun x h => h.1, hs'.mono fun x h => h.2.1⟩, hs'.mono fun x h => h.2.2.1⟩, ⟨.inl hC, hs'.mono fun x h => h.2.2.2.1⟩, .inl hD,
    hs'.mono fun x h => h.2.2.2.2⟩

/-- Over ℂ the points left out contain no open region. -/
theorem rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.conditions rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.body rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have key : ∀ a b d D : ℂ, b ≠ 0 → D ≠ 0 → (HasNonzeroDerivativeNear t fun v => 1 + d * (a + b * v) * D⁻¹) ∨
      ∀ᶠ v in 𝓝 t, 1 + d * (a + b * v) * D⁻¹ ∈ Complex.slitPlane := by
    intro a b d D b0 hD
    by_cases hd : d = 0
    · exact .inr (.of_forall fun v => by simp [hd])
    · exact .inl (((HasNonzeroDerivativeNear.var t).const_mul (mul_ne_zero (mul_ne_zero hd (inv_ne_zero hD)) b0)).const_add (1 + d * a * D⁻¹)
        |>.congr fun v => by ring)
  have hc : ∀ i : String, i = "b" → env i ≠ 0 := by
    rintro _ rfl
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts])
  simp only [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  all_goals
    simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts, rubi01_01_01_03Rule078ThreeLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs ⊢
  · exact ⟨.inl hcs.2.2.2.2.1, key _ _ _ _ hcs.2.2.2.1 hcs.2.2.2.2.1⟩
  · exact ⟨.inl hcs.2.2.2.2.2, key _ _ _ _ hcs.2.2.2.1 hcs.2.2.2.2.2⟩

/-- Instance: `a = b = c = e = 1`, `d = f = -1`, `m = 1/2`, `n = p = -1`, at `x = 0`. -/
theorem rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_real : rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_off_cut_of_point rfl rfl (by simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts]) appellF1_allHeadsHaveMeaning_real rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts_leaves_a_point
    fun E hE env hcs t hF ho => rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts_at_point (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (AppellF1DerivativeLaws.real (by simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.heads]) hE) env hcs t hF (ho.mono fun _ h =>
        ⟨.inl (sub_lt_self 1 (h _ (by simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts])).2), .inl (sub_lt_self 1 (h _ (by simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts])).2)⟩)

/-- Instance: `a = b = c = e = 1`, `d = f = -1`, `m = 1/2`, `n = p = -1`, at `x = 0`. -/
theorem rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_off_all_cuts : rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.heads .complex :=
  holdsOffAllCutsWithHeads_complex_off_cut_of_point rfl rfl (by simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts]) appellF1_allHeadsHaveMeaning_complex rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts_thin
    fun E hE env hcs t hF ho => rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts_at_point (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (AppellF1DerivativeLaws.complex (by simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.heads]) hE) env hcs t hF (ho.mono fun _ h =>
        ⟨.inl (by rw [sub_sub_cancel]; exact (h _ (by simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts])).2), .inl (by rw [sub_sub_cancel]; exact (h _ (by simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts])).2)⟩)

theorem rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_complex : rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_off_all_cuts

/-- The printed result holds for every integer `n` and `p` wherever `1 + d (a + b x)/(b c - a d)` and `1 + f (a + b x)/(b e - a f)` are off the cuts of
the Appell function, `(-∞, 0]`. -/
def rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm with
  id := rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm.id ++ "AwayFromBranchCuts"
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0)),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
  offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))),
    (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))),
    (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))]
  description := "RUBI 1.1.1.3 #66 for every integer n and p, off the cuts of the Appell function" }

/-- The heads `rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.appellF1]

/-- Instance: `a = b = c = e = 1`, `d = f = -1`, `m = 1/2`, `n = p = -1`, at `x = 0`. -/
theorem rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_real : rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormAwayFromBranchCuts.heads .real :=
  rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_real

/-- Instance: `a = b = c = e = 1`, `d = f = -1`, `m = 1/2`, `n = p = -1`, at `x = 0`. -/
theorem rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_complex : rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts_holds_off_all_cuts

/-- The printed result also holds for negative integers `n` and `p` if `m` is not an integer and `d/(b c - a d) ≥ 0` or `f/(b e - a f) ≥ 0`: the arguments
`-d (a + b x)/(b c - a d)` and `-f (a + b x)/(b e - a f)` stay below 1. -/
def rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne : CalculusRule := { rubi01_01_01_03Rule078ThreeLinearPowersClosedForm with
  id := rubi01_01_01_03Rule078ThreeLinearPowersClosedForm.id ++ "ArgumentsBelowOne"
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.or (.nint (.var "n")) (.ge (.var "n") (.int 0))) (.or (.nint (.var "m")) (.eq (.var "d") (.int 0))),
    .or (.or (.nint (.var "n")) (.ge (.var "n") (.int 0))) (.ge (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0)),
    .or (.or (.nint (.var "p")) (.ge (.var "p") (.int 0))) (.or (.nint (.var "m")) (.eq (.var "f") (.int 0))),
    .or (.or (.nint (.var "p")) (.ge (.var "p") (.int 0))) (.ge (.app2 .mul (.var "f") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0)),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
  description := "RUBI 4.17.3.0 1.1.1.3 #78 also for negative integers n and p whose argument of the Appell function stays below 1" }

/-- The heads `rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne` uses, with their registered meanings. -/
def rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne.heads : List HeadSemantics := [OSR.Heads.appellF1]

/-- `rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne` over a field where `r w` stays off the cut for `r ≥ 0` and a base `w` of a power. -/
theorem rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) (h0 : Off 0) (hr : ∀ r w q : 𝕜, I.lt 0 r → (∀ k : ℤ, ¬q = k) → P.powDefined w q → Off (-(r * w))) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne.conditions rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne.body rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne.result := by
  intro env hcs t hF
  refine rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts_at_point K A H env ?_ t hF (hF.mono fun v hv => ?_)
  · simp only [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne, rubi01_01_01_03Rule078ThreeLinearPowersClosedFormAwayFromBranchCuts, List.forall_mem_cons] at hcs ⊢
    exact ⟨hcs.1, hcs.2.2.2.1, hcs.2.2.2.2.2.2⟩
  simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne, rubi01_01_01_03Rule078ThreeLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, I.toInt?_eq, K.pow_neg_one] at hcs hv ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨h1, h2, h3, h6, h4, h5, -, b0, hC, hD⟩ := hcs
  obtain ⟨⟨p1, p2⟩, p3⟩ := hv
  have aux : ∀ d D : 𝕜, ¬D = 0 → (∀ k : ℤ, ¬m = k) ∨ d = 0 → I.lt 0 (d * D⁻¹) ∨ d = 0 ∨ D = 0 → Off (-(d * (a + b * v) * D⁻¹)) := by
    intro d D hD h6 h7
    rw [show d * (a + b * v) * D⁻¹ = d * D⁻¹ * (a + b * v) by ring]
    rcases h6 with h6 | rfl
    · rcases h7 with h7 | rfl | h7
      · exact hr _ _ m h7 h6 p1
      · simpa using h0
      · exact absurd h7 hD
    · simpa using h0
  constructor
  · by_cases hn : (∀ k : ℤ, ¬n = k) ∨ I.lt 0 n ∨ n = 0
    · exact (AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (mul_ne_zero b0 (inv_ne_zero hC))
        (H.exponent_not_int_and_pos_or_eq_natCast (h1.imp_right (·.2)) hn) p2 (by linear_combination -(mul_inv_cancel₀ hC))).1
    · exact .inl (aux d _ hC (h2.resolve_left hn) (h3.resolve_left hn).2)
  · by_cases hp : (∀ k : ℤ, ¬p = k) ∨ I.lt 0 p ∨ p = 0
    · exact (AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (mul_ne_zero b0 (inv_ne_zero hD))
        (H.exponent_not_int_and_pos_or_eq_natCast (h6.imp_right (·.2)) hp) p3 (by linear_combination -(mul_inv_cancel₀ hD))).1
    · exact .inl (aux f _ hD (h4.resolve_left hp) (h5.resolve_left hp).2)

/-- Instance: `a = 0`, `b = c = d = e = f = 1`, `m = 1/2`, `n = p = -1`, at `x = 1`. -/
theorem rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne_holds_real : rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne.heads .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne.heads]) hE) one_pos fun r w q h1 h2 h3 => by
      have h4 : 0 < r := h1
      linarith [mul_pos h4 (h3.resolve_right fun h => h.2.elim h2)]⟩

/-- Instance: `a = 0`, `b = c = d = e = f = 1`, `m = 1/2`, `n = p = -1`, at `x = 1`. -/
theorem rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne_holds_off_all_cuts : rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne.heads .complex :=
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne.heads]) hE) (by simp) fun r w q h1 h2 h3 =>
      one_sub_neg_mul_mem_slitPlane (by simpa [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, and_comm] using h1)
        (h3.resolve_right fun h => h.2.elim h2)⟩

theorem rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne_holds_complex : rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne.heads .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne_holds_off_all_cuts

/-- The printed result also holds for negative integers `n` and `p` if `m` is not an integer and `d/(b c - a d) ≥ 0` or `f/(b e - a f) ≥ 0`: the arguments
`-d (a + b x)/(b c - a d)` and `-f (a + b x)/(b e - a f)` stay below 1. -/
def rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormArgumentsBelowOne : CalculusRule := { rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm with
  id := rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm.id ++ "ArgumentsBelowOne"
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.or (.nint (.var "n")) (.ge (.var "n") (.int 0))) (.or (.nint (.var "m")) (.eq (.var "d") (.int 0))),
    .or (.or (.nint (.var "n")) (.ge (.var "n") (.int 0))) (.ge (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0)),
    .or (.or (.nint (.var "p")) (.ge (.var "p") (.int 0))) (.or (.nint (.var "m")) (.eq (.var "f") (.int 0))),
    .or (.or (.nint (.var "p")) (.ge (.var "p") (.int 0))) (.ge (.app2 .mul (.var "f") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0)),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
  description := "RUBI 1.1.1.3 #66 also for negative integers n and p whose argument of the Appell function stays below 1" }

/-- The heads `rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormArgumentsBelowOne` uses, with their registered meanings. -/
def rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormArgumentsBelowOne.heads : List HeadSemantics := [OSR.Heads.appellF1]

/-- Instance: `a = 0`, `b = c = d = e = f = 1`, `m = 1/2`, `n = p = -1`, at `x = 1`. -/
theorem rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormArgumentsBelowOne_holds_real : rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormArgumentsBelowOne.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormArgumentsBelowOne.heads .real :=
  rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne_holds_real

/-- Instance: `a = 0`, `b = c = d = e = f = 1`, `m = 1/2`, `n = p = -1`, at `x = 1`. -/
theorem rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormArgumentsBelowOne_holds_complex : rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormArgumentsBelowOne.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedFormArgumentsBelowOne.heads .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule078ThreeLinearPowersClosedFormArgumentsBelowOne_holds_off_all_cuts

end OSR.Rubi
