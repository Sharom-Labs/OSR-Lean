module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRule058
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AppellF1Calc
import OSR.Toolkit.BinomialClosedFormsOffCut
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Two quadratic powers on the written Appell chart -/

namespace OSR.Rubi

namespace QuadraticAppell

/-- The first written Appell argument. -/
def firstArgument : Expr :=
  .app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))
    (.pow (.var "a") (.int (-1)))

/-- The second written Appell argument. -/
def secondArgument : Expr :=
  .app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2)))
    (.pow (.var "c") (.int (-1)))

/-- The expressions that must avoid the principal power cut. -/
def cuts : List Expr := [.app2 .sub (.int 1) firstArgument, .app2 .sub (.int 1) secondArgument]

end QuadraticAppell

open QuadraticAppell

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The printed Appell formula on the chart away from the two argument cuts. -/
def rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart : CalculusRule := { rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate with
  id := "integration.rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:69"
  offCutReal := cuts
  offCutComplex := cuts
  conditions := [
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "q")) (.gt (.var "c") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)] }


noncomputable def rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.heads : List HeadSemantics := rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate.heads

private theorem at_point [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) (env : String → 𝕜)
    (hcs : ∀ c ∈ rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.body)
    (ho : ∀ᶠ v in 𝓝 t, Off (evalWithPowers I P (Function.update env "x" v) firstArgument) ∧
      Off (evalWithPowers I P (Function.update env "x" v) secondArgument)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.result) ∧
    HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.result)
      (evalWithPowers I P (Function.update env "x" t) rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.body) t := by
  simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate, firstArgument, secondArgument, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ho ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨ha, hc, a0, c0⟩ := hcs
  have hB : ¬IsNonpositiveInteger (2⁻¹ : 𝕜) := Hypergeometric2F1DerivativeLaws.half_not_isNonpositiveInteger (by field_simp)
  obtain ⟨hF2, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have split (a b p w : 𝕜) (ha : a ≠ 0) (hp : (∃ k : ℤ, p = k) ∨ I.lt 0 a)
      (h : P.powDefined (a + b * w) p) :
      P.powDefined a p ∧ P.pow (a + b * w) p = P.pow a p * P.pow (1 - -(b * w * a⁻¹)) p := by
    rw [show 1 - -(b * w * a⁻¹) = a⁻¹ * (a + b * w) by field_simp; ring]
    rcases hp with ⟨k, rfl⟩ | hp
    · exact ⟨K.int_defined _ _ ha, by rw [K.pow_int, K.pow_int, K.pow_int, ← mul_zpow, mul_inv_cancel_left₀ ha]⟩
    · exact (H.split A hp h).2
  obtain ⟨D₁, E₁⟩ := split a b p (t ^ 2) a0 ha p2
  obtain ⟨D₂, E₂⟩ := split c d q (t ^ 2) c0 hc p4
  refine ⟨⟨⟨D₁, D₂⟩, ⟨.inl a0, .inl c0⟩, (ho.1.and ho.2).mono fun _ h =>
    ⟨by field_simp; norm_num, hB, .inl h.1, .inl h.2⟩⟩, ?_⟩
  have o₁ := ho.1.self_of_nhds
  have o₂ := ho.2.self_of_nhds
  have key : ∀ b a v : 𝕜, -(b * v ^ 2 * a⁻¹) = -(b * a⁻¹) * v ^ 2 := fun b a v => by ring
  simp only [key] at o₁ o₂ E₁ E₂ ⊢
  have h := (H.hasDerivAt_mul_left (b₁ := -p) (b₂ := -q) (w := fun v => v ^ 2) (y := fun v => v)
    (σ := 2) hB (.inl o₁) (.inl o₂) ((hasDerivAt_id' t).congr_deriv (by field_simp))
    (hasDerivAt_pow 2 t) (by push_cast; ring)).const_mul (P.pow a p * P.pow c q)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, E₁, E₂]
  ring

private theorem leaves_a_point (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.conditions rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.body rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.offCutReal := by
  intro env hcs ⟨t, ht⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have ht := ht.self_of_nhds
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real]
  simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate, cuts, firstArgument, secondArgument,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq,
    K.pow_neg_one, K.pow_two, sub_neg_eq_add] at hcs ht ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨ha, hc, a0, c0⟩ := hcs
  have transfer (l u r : ℝ) (h : (∃ k : ℤ, r = k) ∨ 0 < l) (hu : 0 < l⁻¹ * u) :
      (PowerExtension.realWithHeads E).powDefined u r :=
    h.elim (fun hk => .inr ⟨right_ne_zero_of_mul hu.ne', hk⟩)
      fun hl => .inl ((mul_pos_iff_of_pos_left (inv_pos.2 hl)).1 hu)
  have germ₁ : Continuous (fun x : ℝ => 1 + b * x ^ 2 * a⁻¹) := by fun_prop
  have germ₂ : Continuous (fun x : ℝ => 1 + d * x ^ 2 * c⁻¹) := by fun_prop
  have lift (x : ℝ) (h₁ : 0 < 1 + b * x ^ 2 * a⁻¹) (h₂ : 0 < 1 + d * x ^ 2 * c⁻¹) :
      (PowerExtension.realWithHeads E).powDefined (a + b * x ^ 2) p ∧
      (PowerExtension.realWithHeads E).powDefined (c + d * x ^ 2) q := by
    refine ⟨transfer _ _ _ ha ?_, transfer _ _ _ hc ?_⟩
    · convert h₁ using 1; field_simp
    · convert h₂ using 1; field_simp
  have h₁ := germ₁.continuousAt.eventually (lt_mem_nhds (a := 0) (b := (fun x : ℝ => 1 + b * x ^ 2 * a⁻¹) 0) (by simp))
  have h₂ := germ₂.continuousAt.eventually (lt_mem_nhds (a := 0) (b := (fun x : ℝ => 1 + d * x ^ 2 * c⁻¹) 0) (by simp))
  have hQ := (h₁.and h₂).mono fun x hx => lift x hx.1 hx.2
  exact ⟨0, ⟨hQ.mono fun _ h => h.1, hQ.mono fun _ h => h.2⟩, ⟨.inl a0, h₁⟩, .inl c0, h₂⟩

private theorem cuts_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.conditions rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.body rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t _ e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have key (d c : ℂ) (c0 : c ≠ 0) : (HasNonzeroDerivativeNear t fun x => 1 + d * x ^ 2 * c⁻¹) ∨
      ∀ᶠ x in 𝓝 t, 1 + d * x ^ 2 * c⁻¹ ∈ Complex.slitPlane := by
    by_cases hd : d = 0
    · exact .inr (.of_forall fun x => by simp [hd])
    · exact .inl ((((HasNonzeroDerivativeNear.sq t).const_mul (mul_ne_zero hd (inv_ne_zero c0))).const_add 1).congr fun x => by ring)
  simp only [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, cuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  all_goals
    simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, firstArgument, secondArgument, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs ⊢
    obtain ⟨-, -, c0, e0⟩ := hcs
  · exact ⟨.inl c0, key _ _ c0⟩
  · exact ⟨.inl e0, key _ _ e0⟩

theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart_holds_real : rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_off_cut_of_point rfl rfl (by simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, cuts]) appellF1_allHeadsHaveMeaning_real leaves_a_point
    fun E hE env hcs t hF ho => at_point (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (AppellF1DerivativeLaws.real (by simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.heads, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate.heads, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm.heads]) hE) env hcs t hF (ho.mono fun _ h =>
        ⟨(sub_pos.mp (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.x = "x" from rfl] using (h (.app2 .sub (.int 1) firstArgument) (by simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, cuts])).2)), (sub_pos.mp (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.x = "x" from rfl] using (h (.app2 .sub (.int 1) secondArgument) (by simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, cuts])).2))⟩)

theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart_holds_off_all_cuts : rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.HoldsOffAllCutsWithHeads rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.heads .complex :=
  holdsOffAllCutsWithHeads_complex_off_cut_of_point rfl rfl (by simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, cuts]) appellF1_allHeadsHaveMeaning_complex cuts_thin
    fun E hE env hcs t hF ho => at_point (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (AppellF1DerivativeLaws.complex (by simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.heads, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate.heads, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm.heads]) hE) env hcs t hF (ho.mono fun _ h =>
        ⟨(by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.x = "x" from rfl] using (h (.app2 .sub (.int 1) firstArgument) (by simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, cuts])).2), (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.x = "x" from rfl] using (h (.app2 .sub (.int 1) secondArgument) (by simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, cuts])).2)⟩)

theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart_holds_complex : rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.heads .complex := .of_off_all_cuts (by decide) rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart_holds_off_all_cuts

/-- The first Appell argument is zero and the first exponent is negative. -/
theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart_instance_real :
    let env : String → ℝ := fun k => if k = "a" ∨ k = "c" ∨ k = "e" then 1 else if k = "p" then -1 else 0
    (∀ c ∈ rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.body := by
  norm_num [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

/-- The first Appell argument is zero and the first exponent is negative. -/
theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart_instance_complex :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "c" ∨ k = "e" then 1 else if k = "p" then -1 else 0
    (∀ c ∈ rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.body := by
  norm_num [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff]

end

end OSR.Rubi
