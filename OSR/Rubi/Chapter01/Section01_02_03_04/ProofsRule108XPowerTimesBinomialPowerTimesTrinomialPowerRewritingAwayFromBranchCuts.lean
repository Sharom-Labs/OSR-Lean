module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.VariesQuadratic

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the reversed trinomial and the independent variable off the cuts of their new powers. -/
def rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts"
    offCutComplex := [.var "x", .app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))] }

/-- The rule uses no additional semantic heads. -/
noncomputable def rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: all coefficients, `m` and `n` equal `1`, `mn=-1`, `mn2=-2`, `p=q=1/2`, `k(p)=0`, at `x=1`. -/
theorem rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts.heads
      rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts,
    rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "n" = n, env "q" = q, env "p" = p, env "mn" = mn, env "mn2" = mn2 at hc hF ⊢
  generalize I.ext.fn "k" [p] = j at hc ⊢
  obtain ⟨rfl, rfl, -, -, hpN, hk, -, -, -, hb, -⟩ := hc
  obtain ⟨hkd, k, rfl⟩ := hk
  simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or] at ⊢
  have hn : n ≠ 0 := fun h => lt_irrefl (0 : ℝ) (by simpa [h] using hpN.2.2)
  let X (v : ℂ) := P.pow v n
  let W (v : ℂ) := c + b * X v + a * P.pow v (2 * n)
  let U (v : ℂ) := a + b * P.pow v (-1 * n) + c * P.pow v (-2 * n)
  let s : ℂ := -1 * 2 * n
  let r : ℂ := p + -1 * (k : ℂ)
  have dX : ∀ᶠ v in 𝓝 t, P.powDefined v n := hF.mono fun _ hv => hv.1.2.1
  have twoX (v : ℂ) (hv : P.powDefined v n) : P.powDefined v (2 * n) ∧ P.pow v (2 * n) = (X v) ^ 2 := by
    have h := L.alg.mul_int v n 2 hv
    simpa only [Int.cast_ofNat, mul_comm n, zpow_ofNat] using h
  have dX' : ∀ᶠ v in 𝓝 t, HasStrictDerivAt X (n * X v * v⁻¹) v ∧ (n * X v * v⁻¹) ≠ 0 := dX.mono fun v hv => by
    have h := hasStrictDerivAt_mul_pow L.pow hv (1 : ℂ)
    simp only [one_mul] at h
    exact ⟨h, mul_ne_zero (mul_ne_zero hn (L.alg.ne_zero _ _ hv)) (inv_ne_zero (L.pow.ne_zero _ _ hv))⟩
  have wVar : HasNonzeroDerivativeNear t W := by
    have h := hasNonzeroDerivativeNear_quadratic (b := b) (c := a)
      ⟨fun v => n * X v * v⁻¹, nhdsWithin_le_nhds (dX'.mono fun _ h => ⟨h.1.hasDerivAt, h.2⟩)⟩
      (dX'.mono fun _ hv => hv.1.hasDerivAt.differentiableAt) (.inl hb)
    obtain ⟨S, hS⟩ := h.const_add c
    refine ⟨S, ?_⟩
    filter_upwards [hS, nhdsWithin_le_nhds dX.eventually_nhds] with v hv hd
    exact ⟨hv.1.congr_of_eventuallyEq (hd.mono fun w hw => by dsimp only [W]; rw [(twoX w hw).2]; ring), hv.2⟩
  refine ⟨⟨⟨.of_forall fun _ => trivial, HasNonzeroDerivativeNear.var t⟩,
    ⟨dX.mono fun v hv => ⟨hv, (twoX v hv).1⟩, wVar⟩⟩, fun ⟨cut1, cut2⟩ => ?_⟩
  have hv (z : ℂ) : P.powDefined t z := .inl cut1
  have hw (z : ℂ) : P.powDefined (W t) z := .inl cut2
  have ht := Complex.slitPlane_ne_zero cut1
  have hW := Complex.slitPlane_ne_zero cut2
  have hU : P.powDefined (U t) p := by simpa only [U, show (2 : ℂ) * (-1 * n) = -2 * n by ring] using hF.self_of_nhds.2.2
  have ho (z : ℂ) : P.powDefined 1 z := .inl (by simp [Complex.mem_slitPlane_iff])
  have l : HasLogarithmicDerivativeAt (fun x : ℂ => x) t⁻¹ t :=
    ⟨ht, (hasDerivAt_id' t).congr_deriv (by simp [ht])⟩
  have dW : HasDerivAt W (b * (n * X t * t⁻¹) + a * (2 * X t * (n * X t * t⁻¹))) t := by
    have dx := dX'.self_of_nhds.1.hasDerivAt
    have d := (((dx.const_mul b).const_add c).add ((dx.fun_pow 2).const_mul a))
    refine (d.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq ?_
    exact dX.mono fun v hv => by
      change W v = c + b * X v + a * X v ^ 2
      dsimp only [W]
      rw [(twoX v hv).2]
  have idU : ∀ᶠ v in 𝓝 t, U v = 1 * P.pow v s * P.pow (W v) 1 * P.pow 1 0 := dX.mono fun v hv => by
    have h1 := (L.alg.mul_int v n (-1) hv).2
    have h2 := (L.alg.mul_int v n (-2) hv).2
    have hX := L.alg.ne_zero _ _ hv
    simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, zpow_neg_one, zpow_neg, zpow_ofNat, pow_one] at h1 h2
    rw [show s = n * (-2) by dsimp only [s]; ring, h2, L.pow.pow_one, pow_one_zero L, one_mul, mul_one]
    dsimp only [U, W, X]
    rw [show -1 * n = n * -1 by ring, show -2 * n = n * -2 by ring, h1, h2, (twoX v hv).2]
    change _ = ((P.pow v n) ^ 2)⁻¹ * (c + b * P.pow v n + a * (P.pow v n) ^ 2)
    generalize P.pow v n = z at hX ⊢
    field_simp
    ring
  obtain ⟨-, hD, hN, dh, he⟩ := L.hasDerivAt_product_pow_factor_zero (U := U) (V := fun v => v) (W := W) (Z := fun _ => 1)
    (a := 1) (m := s) (n := 1) (q := 0) (k := k) (e := r) (p := p) (t := t)
    rfl idU hU l (HasLogarithmicDerivativeAt.of_deriv dW hW) (HasLogarithmicDerivativeAt.const one_ne_zero t) hv hw ho
  obtain ⟨hm, hnx, hbin⟩ := hF.self_of_nhds.1
  refine ⟨⟨⟨hv _, hnx, hbin⟩, ⟨hnx, (twoX t hnx).1⟩, hw p⟩,
    ⟨⟨⟨hkd, hv _⟩, ⟨hv _, hv _⟩, hkd, hD⟩, ⟨⟨hnx, (twoX t hnx).1⟩, hkd, hw r⟩,
      L.alg.ne_zero _ _ (hw r)⟩, ?_, ?_⟩
  · simp only [one_zpow, one_mul, zero_mul, pow_one_zero L, mul_one] at dh
    refine dh.congr_of_eventuallyEq ?_
    refine (L.pow.defined_nhds _ _ (hv (s * r))).mono fun v dv => ?_
    change P.pow v (2 * n * r) * P.pow (U v) r * (P.pow (W v) r)⁻¹ =
      P.pow (U v) r * (P.pow v (s * r) * P.pow (W v) r)⁻¹
    rw [show 2 * n * r = -(s * r) by dsimp only [s]; ring, L.pow_neg dv, mul_inv]
    ring
  · simp only [one_zpow, one_mul, zero_mul, pow_one_zero L, mul_one] at he
    simp only [show (2 : ℂ) * (-1 * n) = -2 * n by ring]
    change P.pow t (2 * n * r) * P.pow (U t) r * (P.pow (W t) r)⁻¹ *
      (P.pow t (m + s * p) * P.pow (d + e * X t) q * P.pow (W t) p) =
      P.pow t m * P.pow (d + e * X t) q * P.pow (U t) p
    rw [show 2 * n * r = -(s * r) by dsimp only [s]; ring, L.pow_neg (hv _),
      (L.alg.add t m (s * p) hm (hv _)).2]
    rw [mul_inv] at he
    linear_combination (P.pow t m * P.pow (d + e * X t) q) * he

private def reversedTrinomialSampleHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }

private noncomputable def reversedTrinomialSample : String → ℂ
  | "mn" => -1
  | "mn2" => -2
  | "p" | "q" => 1 * 2⁻¹
  | _ => 1

private theorem reversedTrinomialSample_noninteger : ¬ ∃ k : ℤ, (1 * 2⁻¹ : ℂ) = k := by
  rintro ⟨k, hk⟩
  have hr := congrArg Complex.re hk
  norm_num [Complex.inv_re, Complex.normSq_apply] at hr
  have : (2 * k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * k = 1 by linarith)
  omega

/-- A nonzero source instance with `k(p) = 0` at `x = 1`. -/
theorem rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts_applies_complex :
    let r := rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ),
      let I := FieldInterpretation.complex.withHeadInterpretation E
      let P := PowerExtension.complexWithHeads E
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
        DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
        evalWithPowers I P env r.body ≠ 0 := by
  refine ⟨reversedTrinomialSampleHeads, reversedTrinomialSample, ?_, ?_, ?_⟩
  · simp only [rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts,
      rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [reversedTrinomialSample, reversedTrinomialSampleHeads, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue?_eq_some_iff]
    exact fun k hk => reversedTrinomialSample_noninteger ⟨k, by simpa using hk⟩
  · apply (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2
    refine ⟨?_, ?_⟩
    · simp only [rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts,
        rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]
      read_rule
      norm_num [reversedTrinomialSample, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff]
    · intro u hu
      simp only [rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts,
        List.mem_cons, List.not_mem_nil, or_false] at hu
      obtain rfl | rfl := hu <;>
        norm_num [DefinedWithPowers, evalWithPowers, reversedTrinomialSample, PowerExtension.complexWithHeads,
          Complex.mem_slitPlane_iff, Complex.cpow_ofNat]
  · simp only [rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAwayFromBranchCuts,
      rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]
    read_rule
    norm_num [reversedTrinomialSample, PowerExtension.complexWithHeads, Complex.cpow_ne_zero_iff]

end OSR.Rubi
