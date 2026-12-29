module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRule074
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AppellF1Calc
import OSR.Toolkit.BinomialClosedFormsOffCut
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Two binomial powers on the written Appell chart -/

namespace OSR.Rubi

namespace WeightedMonomialAppell

/-- The first written Appell argument. -/
def firstArgument : Expr :=
  .app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))
    (.pow (.var "a") (.int (-1)))

/-- The second written Appell argument. -/
def secondArgument : Expr :=
  .app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n")))
    (.pow (.var "c") (.int (-1)))

/-- The expressions that must avoid the principal power cut. -/
def cuts : List Expr := [.app2 .sub (.int 1) firstArgument, .app2 .sub (.int 1) secondArgument]

end WeightedMonomialAppell

open WeightedMonomialAppell

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}


/-- The printed Appell formula on the chart away from its two argument cuts. -/
def rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart : CalculusRule :=
  { rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate with
    id := "integration.rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:65"
    conditions := [.or (.int (.var "p")) (.gt (.var "a") (.int 0)),
      .or (.int (.var "q")) (.gt (.var "c") (.int 0)),
      .ne (.var "a") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "c") (.int 0),
      .or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0))]
    offCutReal := cuts
    offCutComplex := cuts }

noncomputable def rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.heads : List HeadSemantics :=
  rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate.heads

private theorem at_point (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) (env : String → 𝕜)
    (hcs : ∀ c ∈ rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.body)
    (ho : ∀ᶠ v in 𝓝 t, Off (evalWithPowers I P (Function.update env "x" v) firstArgument) ∧
      Off (evalWithPowers I P (Function.update env "x" v) secondArgument)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.result) ∧
    HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.result)
      (evalWithPowers I P (Function.update env "x" t) rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.body) t := by
  simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate, firstArgument, secondArgument, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ho ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨ha, hc, a0, n0, c0, hB'⟩ := hcs
  have hB : ¬IsNonpositiveInteger ((m + 1) * n⁻¹) :=
    hB'.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h.2) fun h => H.pos _ h.2
  have hm : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  obtain ⟨⟨hF1, hF3, hF2⟩, -, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have p3 := hF3.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have e0 := left_ne_zero_of_mul u0
  have t0 := K.ne_zero _ _ p3
  have split (a b p w : 𝕜) (ha : a ≠ 0) (hp : (∃ k : ℤ, p = k) ∨ I.lt 0 a)
      (h : P.powDefined (a + b * w) p) :
      P.powDefined a p ∧ P.pow (a + b * w) p = P.pow a p * P.pow (1 - -(b * w * a⁻¹)) p := by
    rw [show 1 - -(b * w * a⁻¹) = a⁻¹ * (a + b * w) by field_simp; ring]
    rcases hp with ⟨k, rfl⟩ | hp
    · exact ⟨K.int_defined _ _ ha, by rw [K.pow_int, K.pow_int, K.pow_int, ← mul_zpow, mul_inv_cancel_left₀ ha]⟩
    · exact (H.split A hp h).2
  obtain ⟨D₁, E₁⟩ := split a b p (P.pow t n) a0 ha p2
  obtain ⟨D₂, E₂⟩ := split c d q (P.pow t n) c0 hc p4
  refine ⟨⟨⟨⟨⟨D₁, D₂⟩, hF1.mono fun _ h => K.defined_add_one h⟩, .inl ⟨e0, hm⟩⟩,
    ⟨.inl n0, ⟨hF3, .inl a0⟩, hF3, .inl c0⟩,
    (ho.1.and ho.2).mono fun _ h => ⟨by ring, hB, .inl h.1, .inl h.2⟩⟩, ?_⟩
  have o₁ := ho.1.self_of_nhds
  have o₂ := ho.2.self_of_nhds
  have key : ∀ b a v : 𝕜, -(b * P.pow v n * a⁻¹) = -(b * a⁻¹) * P.pow v n := fun b a v => by ring
  simp only [key] at o₁ o₂ E₁ E₂ ⊢
  have h := (H.hasDerivAt_mul_left (b₁ := -p) (b₂ := -q) (w := fun v => P.pow v n)
    (y := fun v => P.pow (e * v) (m + 1)) (σ := n * t⁻¹ * P.pow (e * t) (m + 1))
    hB (.inl o₁) (.inl o₂) ((K.hasDerivAt_const_mul_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp))
    (K.hasDerivAt_pow_div p3) (by field_simp)).mul_const (P.pow a p * P.pow c q * ((m + 1)⁻¹ * e⁻¹))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, K.pow_add_one m u0, E₁, E₂]
  field_simp

private theorem leaves_a_point (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.conditions rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.body rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.offCutReal := by
  intro env hcs ⟨t, ht⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have ht := ht.self_of_nhds
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real]
  simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate, cuts, firstArgument, secondArgument,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq,
    K.pow_neg_one, realWithHeads_pow_eq, sub_neg_eq_add] at hcs ht ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q,
    env "e" = e, env "m" = m at *
  obtain ⟨ha, hc, a0, n0, c0, -⟩ := hcs
  have htN : (PowerExtension.realWithHeads E).powDefined t n := ht.1.2.1
  have t0 := K.ne_zero _ _ htN
  let R := |b * t ^ n * a⁻¹| + |d * t ^ n * c⁻¹|
  have hR : 0 ≤ R := add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨s, hs⟩ := exists_nhds_pos_ratio_and_abs_mul_rpow_lt_one (r := R) n0 t0
  have hchart := hs.mono fun x ⟨hx, hsmall⟩ => by
    let u := x * t⁻¹
    have ex : u * t = x := by dsimp [u]; field_simp
    have hX := ex ▸ (PowerOffCutLaws.real E).scale _ _ _ hx htN
    have exn : x ^ n = u ^ n * t ^ n := by
      rcases htN with ht | ⟨-, k, hk⟩
      · rw [← Real.mul_rpow hx.le ht.le, ex]
      · rw [hk, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← mul_zpow, ex]
    have hsmall' : R * u ^ n < 1 := lt_of_le_of_lt (le_abs_self _) hsmall
    have hZ (B A : ℝ) (hB : |B * t ^ n * A⁻¹| ≤ R) : 0 < 1 + B * x ^ n * A⁻¹ := by
      have hbound : |B * x ^ n * A⁻¹| < 1 := by
        rw [exn, show B * (u ^ n * t ^ n) * A⁻¹ = (B * t ^ n * A⁻¹) * u ^ n by ring, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg hx.le _)]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hx.le _)) hsmall'
      linarith [(abs_lt.1 hbound).1]
    have h₁ := hZ b a (le_add_of_nonneg_right (abs_nonneg _))
    have h₂ := hZ d c (le_add_of_nonneg_left (abs_nonneg _))
    have transfer (l B r : ℝ) (l0 : l ≠ 0) (h : (∃ k : ℤ, r = k) ∨ 0 < l)
        (hZ : 0 < 1 + B * x ^ n * l⁻¹) : (PowerExtension.realWithHeads E).powDefined (l + B * x ^ n) r := by
      have e : l + B * x ^ n = l * (1 + B * x ^ n * l⁻¹) := by field_simp
      rw [e]
      exact h.elim (fun hk => .inr ⟨mul_ne_zero l0 hZ.ne', hk⟩) fun hl => .inl (mul_pos hl hZ)
    have he : u * (e * t) = e * x := by rw [← ex]; ring
    have hE := he ▸ (PowerOffCutLaws.real E).scale _ _ _ hx ht.1.1
    exact (show (PowerExtension.realWithHeads E).powDefined (e * x) m ∧
        (PowerExtension.realWithHeads E).powDefined x n ∧
        (PowerExtension.realWithHeads E).powDefined (a + b * x ^ n) p ∧
        (PowerExtension.realWithHeads E).powDefined (c + d * x ^ n) q ∧
        0 < 1 + b * x ^ n * a⁻¹ ∧ 0 < 1 + d * x ^ n * c⁻¹ from
      ⟨hE, hX, transfer _ _ _ a0 ha h₁, transfer _ _ _ c0 hc h₂, h₁, h₂⟩)
  have hE := hchart.mono fun _ h => h.1
  have hchart := hchart.mono fun _ h => h.2
  have hN := hchart.mono fun _ h => h.1
  have hA := hchart.mono fun _ h => h.2.1
  have hC := hchart.mono fun _ h => h.2.2.1
  exact ⟨s, ⟨⟨hE, hN, hA⟩, hN, hC⟩, ⟨⟨hN, .inl a0⟩, hchart.mono fun _ h => h.2.2.2.1⟩,
    ⟨hN, .inl c0⟩, hchart.mono fun _ h => h.2.2.2.2⟩

private theorem cuts_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.conditions rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.body rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  let n := env "n"
  have key (d c : ℂ) (c0 : c ≠ 0) (n0 : n ≠ 0)
      (hN : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v n) : (HasNonzeroDerivativeNear t fun x => 1 + d * (PowerExtension.complexWithHeads E).pow x n * c⁻¹) ∨
      ∀ᶠ x in 𝓝 t, 1 + d * (PowerExtension.complexWithHeads E).pow x n * c⁻¹ ∈ Complex.slitPlane := by
    by_cases hd : d = 0
    · exact .inr (.of_forall fun x => by simp [hd])
    · exact .inl (((((HasNonzeroDerivativeNear.var t).pow n0 hN).const_mul (mul_ne_zero hd (inv_ne_zero c0))).const_add 1).congr fun x => by change 1 + d * x ^ n * c⁻¹ = _; ring)
  simp only [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart, cuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  all_goals
    simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate, firstArgument, secondArgument, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
    obtain ⟨-, -, a0, n0, c0, -⟩ := hcs
    have hN := hF.1.2.1
  · exact ⟨⟨hN, .inl a0⟩, key _ _ a0 n0 hN⟩
  · exact ⟨⟨hN, .inl c0⟩, key _ _ c0 n0 hN⟩

theorem rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart_holds_real : rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_off_cut_of_point rfl rfl (by simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart, cuts]) appellF1_allHeadsHaveMeaning_real leaves_a_point
    fun E hE env hcs t hF ho => at_point (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (AppellF1DerivativeLaws.real (by simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.heads, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate.heads, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedForm.heads]) hE) env hcs t hF (ho.mono fun _ h =>
        ⟨(sub_pos.mp (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.x = "x" from rfl] using (h (.app2 .sub (.int 1) firstArgument) (by simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart, cuts])).2)), (sub_pos.mp (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.x = "x" from rfl] using (h (.app2 .sub (.int 1) secondArgument) (by simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart, cuts])).2))⟩)

theorem rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart_holds_off_all_cuts : rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.HoldsOffAllCutsWithHeads rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.heads .complex :=
  holdsOffAllCutsWithHeads_complex_off_cut_of_point rfl rfl (by simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart, cuts]) appellF1_allHeadsHaveMeaning_complex cuts_thin
    fun E hE env hcs t hF ho => at_point (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (AppellF1DerivativeLaws.complex (by simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.heads, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate.heads, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedForm.heads]) hE) env hcs t hF (ho.mono fun _ h =>
        ⟨(by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.x = "x" from rfl] using (h (.app2 .sub (.int 1) firstArgument) (by simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart, cuts])).2), (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.x = "x" from rfl] using (h (.app2 .sub (.int 1) secondArgument) (by simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart, cuts])).2)⟩)

theorem rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart_holds_complex : rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.heads .complex := .of_off_all_cuts (by decide) rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart_holds_off_all_cuts

/-- A negative first exponent is admitted when its Appell argument is off the cut. -/
theorem rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart_instance_real :
    let env : String → ℝ := fun k => if k = "a" ∨ k = "c" ∨ k = "e" ∨ k = "m" then 1 else if k = "p" then -1 else if k = "n" then 2 else 0
    (∀ c ∈ rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.body := by
  norm_num [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

/-- A negative first exponent is admitted when its Appell argument is off the cut. -/
theorem rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart_instance_complex :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "c" ∨ k = "e" ∨ k = "m" then 1 else if k = "p" then -1 else if k = "n" then 2 else 0
    (∀ c ∈ rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart.body := by
  norm_num [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormOnWrittenAppellChart, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply, FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff]
  right
  norm_num [Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]

end

end OSR.Rubi
