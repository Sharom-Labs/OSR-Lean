module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRule066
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

namespace WeightedQuadraticAppell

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

end WeightedQuadraticAppell

open WeightedQuadraticAppell

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The printed Appell formula on the chart away from the two argument cuts. -/
def rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart : CalculusRule := { rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate with
  id := "integration.rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:84"
  offCutReal := cuts
  offCutComplex := cuts
  conditions := [
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "q")) (.gt (.var "c") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))] }


noncomputable def rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.heads : List HeadSemantics := rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.heads

private theorem at_point [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) (env : String → 𝕜)
    (hcs : ∀ c ∈ rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.body)
    (ho : ∀ᶠ v in 𝓝 t, Off (evalWithPowers I P (Function.update env "x" v) firstArgument) ∧
      Off (evalWithPowers I P (Function.update env "x" v) secondArgument)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.result) ∧
    HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.result)
      (evalWithPowers I P (Function.update env "x" t) rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.body) t := by
  simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate, firstArgument, secondArgument, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ho ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨ha, hc, a0, c0, hB'⟩ := hcs
  have hB : ¬IsNonpositiveInteger ((m + 1) * 2⁻¹) :=
    hB'.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) fun h => H.pos _ h
  have hm : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have e0 : e ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have split (a b p w : 𝕜) (ha : a ≠ 0) (hp : (∃ k : ℤ, p = k) ∨ I.lt 0 a)
      (h : P.powDefined (a + b * w) p) :
      P.powDefined a p ∧ P.pow (a + b * w) p = P.pow a p * P.pow (1 - -(b * w * a⁻¹)) p := by
    rw [show 1 - -(b * w * a⁻¹) = a⁻¹ * (a + b * w) by field_simp; ring]
    rcases hp with ⟨k, rfl⟩ | hp
    · exact ⟨K.int_defined _ _ ha, by rw [K.pow_int, K.pow_int, K.pow_int, ← mul_zpow, mul_inv_cancel_left₀ ha]⟩
    · exact (H.split A hp h).2
  obtain ⟨D₁, E₁⟩ := split a b p (t ^ 2) a0 ha p2
  obtain ⟨D₂, E₂⟩ := split c d q (t ^ 2) c0 hc p4
  refine ⟨⟨⟨⟨⟨D₁, D₂⟩, hF1.mono fun _ h => K.defined_add_one h⟩, .inl ⟨e0, hm⟩⟩,
    ⟨.inl a0, .inl c0⟩, (ho.1.and ho.2).mono fun _ h => ⟨by ring, hB, .inl h.1, .inl h.2⟩⟩, ?_⟩
  have o₁ := ho.1.self_of_nhds
  have o₂ := ho.2.self_of_nhds
  have key : ∀ b a v : 𝕜, -(b * v ^ 2 * a⁻¹) = -(b * a⁻¹) * v ^ 2 := fun b a v => by ring
  simp only [key] at o₁ o₂ E₁ E₂ ⊢
  have h := (H.hasDerivAt_mul_left (b₁ := -p) (b₂ := -q) (w := fun v => v ^ 2)
    (y := fun v => P.pow (e * v) (m + 1)) (σ := 2 * t⁻¹ * P.pow (e * t) (m + 1))
    hB (.inl o₁) (.inl o₂) ((K.hasDerivAt_const_mul_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp))
    (hasDerivAt_pow 2 t) (by push_cast; field_simp)).mul_const (P.pow a p * P.pow c q * ((m + 1)⁻¹ * e⁻¹))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, K.pow_add_one m u0, E₁, E₂]
  field_simp

private theorem leaves_a_point (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.conditions rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.body rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.offCutReal := by
  intro env hcs ⟨t, ht⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have ht := ht.self_of_nhds
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real]
  simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate, cuts, firstArgument, secondArgument,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq,
    K.pow_neg_one, K.pow_two, sub_neg_eq_add] at hcs ht ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q,
    env "e" = e, env "m" = m at *
  obtain ⟨ha, hc, a0, c0, -⟩ := hcs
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
  have t0 := right_ne_zero_of_mul (K.ne_zero _ _ ht.1.1)
  have scale : ContinuousAt (fun s : ℝ => s * t) 0 := by fun_prop
  have A : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < 1 + b * (s * t) ^ 2 * a⁻¹ ∧
      0 < 1 + d * (s * t) ^ 2 * c⁻¹ := by
    have scale' : Tendsto (fun s : ℝ => s * t) (𝓝 0) (𝓝 0) := by simpa [ContinuousAt] using scale
    exact (scale'.eventually (h₁.and h₂)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, ⟨hs₁, hs₂⟩, hs⟩ := (A.and self_mem_nhdsWithin).exists
  change 0 < s at hs
  let u := s * t
  have hσ : ∀ᶠ x in 𝓝 u, 0 < x * t⁻¹ := by
    have h : ContinuousAt (fun x : ℝ => x * t⁻¹) u := by fun_prop
    exact h.eventually (lt_mem_nhds (by dsimp [u]; simpa [mul_assoc, t0] using hs))
  have ha' := germ₁.continuousAt.eventually (lt_mem_nhds hs₁)
  have hc' := germ₂.continuousAt.eventually (lt_mem_nhds hs₂)
  have hX : ∀ᶠ x in 𝓝 u, (PowerExtension.realWithHeads E).powDefined (e * x) m := hσ.mono fun x hx => by
    have eq : (x * t⁻¹) * (e * t) = e * x := by field_simp
    exact eq ▸ (PowerOffCutLaws.real E).scale _ _ _ hx ht.1.1
  have hQ := (ha'.and hc').mono fun x hx => lift x hx.1 hx.2
  exact ⟨u, ⟨⟨hX, hQ.mono fun _ h => h.1⟩, hQ.mono fun _ h => h.2⟩, ⟨.inl a0, ha'⟩, .inl c0, hc'⟩

private theorem cuts_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.conditions rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.body rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t _ e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have key (d c : ℂ) (c0 : c ≠ 0) : (HasNonzeroDerivativeNear t fun x => 1 + d * x ^ 2 * c⁻¹) ∨
      ∀ᶠ x in 𝓝 t, 1 + d * x ^ 2 * c⁻¹ ∈ Complex.slitPlane := by
    by_cases hd : d = 0
    · exact .inr (.of_forall fun x => by simp [hd])
    · exact .inl ((((HasNonzeroDerivativeNear.sq t).const_mul (mul_ne_zero hd (inv_ne_zero c0))).const_add 1).congr fun x => by ring)
  simp only [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, cuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  all_goals
    simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, firstArgument, secondArgument, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs ⊢
    obtain ⟨-, -, c0, e0, -⟩ := hcs
  · exact ⟨.inl c0, key _ _ c0⟩
  · exact ⟨.inl e0, key _ _ e0⟩

theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart_holds_real : rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_off_cut_of_point rfl rfl (by simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, cuts]) appellF1_allHeadsHaveMeaning_real leaves_a_point
    fun E hE env hcs t hF ho => at_point (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (AppellF1DerivativeLaws.real (by simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.heads, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.heads, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm.heads]) hE) env hcs t hF (ho.mono fun _ h =>
        ⟨(sub_pos.mp (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.x = "x" from rfl] using (h (.app2 .sub (.int 1) firstArgument) (by simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, cuts])).2)), (sub_pos.mp (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.x = "x" from rfl] using (h (.app2 .sub (.int 1) secondArgument) (by simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, cuts])).2))⟩)

theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart_holds_off_all_cuts : rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.HoldsOffAllCutsWithHeads rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.heads .complex :=
  holdsOffAllCutsWithHeads_complex_off_cut_of_point rfl rfl (by simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, cuts]) appellF1_allHeadsHaveMeaning_complex cuts_thin
    fun E hE env hcs t hF ho => at_point (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (AppellF1DerivativeLaws.complex (by simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.heads, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.heads, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm.heads]) hE) env hcs t hF (ho.mono fun _ h =>
        ⟨(by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.x = "x" from rfl] using (h (.app2 .sub (.int 1) firstArgument) (by simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, cuts])).2), (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.x = "x" from rfl] using (h (.app2 .sub (.int 1) secondArgument) (by simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, cuts])).2)⟩)

theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart_holds_complex : rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.heads .complex := .of_off_all_cuts (by decide) rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart_holds_off_all_cuts

/-- The first Appell argument is zero and the first exponent is negative. -/
theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart_instance_real :
    let env : String → ℝ := fun k => if k = "a" ∨ k = "c" ∨ k = "e" ∨ k = "m" then 1 else if k = "p" then -1 else 0
    (∀ c ∈ rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.body := by
  norm_num [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

/-- The first Appell argument is zero and the first exponent is negative. -/
theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart_instance_complex :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "c" ∨ k = "e" ∨ k = "m" then 1 else if k = "p" then -1 else 0
    (∀ c ∈ rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart.body := by
  norm_num [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply, FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff]
  all_goals first | right; norm_num [Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply] | norm_num



end

end OSR.Rubi
