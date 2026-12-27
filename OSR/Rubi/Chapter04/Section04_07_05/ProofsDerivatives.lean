module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules012To083AndUnreleasedRule072
public import OSR.Rubi.Chapter04.Section04_07_05.StatedDerivatives
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReadsDerivative
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LogAbs
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Rubi section 4.7.5: integrands with the derivative of an unknown function -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm.conditions rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm.body rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  rw [rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm] at hc hF ⊢
  read_powers at hc hF ⊢
  have k := (rd.near (f := "y") (hF.mono fun v hv => ⟨hv.2.1, hv.1.2⟩)).self_of_nhds
  have m1 : env "m" + 1 ≠ 0 := fun h => hc.1 (by linear_combination h)
  have p := (L.pow_succ_exponent hF.self_of_nhds.2.2).1
  refine ⟨_, _, ((L.hasDerivAt_pow_comp k (.inr p)).const_mul (env "q")).mul_const (env "m" + 1)⁻¹, ?_,
    hF.mono fun v hv => ⟨⟨⟨hv.2.1, (L.pow_succ_exponent hv.2.2).1⟩, m1⟩, rfl⟩⟩
  rw [show env "m" + 1 + -1 = env "m" by ring]
  field_simp

/-- The derivative of `y^(m+1) z^(m+1)` from the derivative of `y z`, where `y` and `z` satisfy `C m y`. -/
def Section04_07_05.ProductPowerDerivativeLaw (P : PowerExtension I) (C : 𝕜 → (𝕜 → 𝕜) → 𝕜 → Prop) : Prop :=
  ∀ (y z : 𝕜 → 𝕜) (d m t : 𝕜), C m y t → HasDerivAt (fun v => y v * z v) d t →
    (∀ᶠ v in 𝓝 t, P.powDefined (y v) m ∧ P.powDefined (z v) m) →
    HasDerivAt (fun v => P.pow (y v) (m + 1) * P.pow (z v) (m + 1)) ((m + 1) * P.pow (y t) m * P.pow (z t) m * d) t

/-- If the powers of a product are the products of the powers. -/
theorem Section04_07_05.hasDerivAt_pow_mul_pow_of_hasDerivAt_mul (L : InterpretationLaws I P) {y z : 𝕜 → 𝕜} {d m t : 𝕜} (hd : HasDerivAt (fun v => y v * z v) d t)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined (y v) m ∧ P.powDefined (z v) m)
    (hm : ∀ u w, P.powDefined u m → P.powDefined w m → P.powDefined (u * w) m ∧ P.pow (u * w) m = P.pow u m * P.pow w m) :
    HasDerivAt (fun v => P.pow (y v) (m + 1) * P.pow (z v) (m + 1)) ((m + 1) * P.pow (y t) m * P.pow (z t) m * d) t := by
  obtain ⟨h1, h2⟩ := h.self_of_nhds
  obtain ⟨p1, p2⟩ := hm _ _ h1 h2
  refine ((L.hasDerivAt_pow_comp (p := m + 1) hd (.inr (L.pow_succ_exponent p1).1)).congr_deriv ?_).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)
  · rw [show m + 1 + -1 = m by ring, p2]
    ring
  · obtain ⟨q1, q2⟩ := hm _ _ hv.1 hv.2
    simp only [(L.pow_succ_exponent q1).2, (L.pow_succ_exponent hv.1).2, (L.pow_succ_exponent hv.2).2, q2]
    ring

theorem Section04_07_05.mul_pow_of_int_exponent (L : InterpretationLaws I P) {m : 𝕜} (hm : ∃ k : ℤ, m = k) (u w : 𝕜) (h1 : P.powDefined u m)
    (h2 : P.powDefined w m) : P.powDefined (u * w) m ∧ P.pow (u * w) m = P.pow u m * P.pow w m := by
  obtain ⟨k, rfl⟩ := hm
  exact ⟨L.pow.int_defined _ k (mul_ne_zero (L.pow.ne_zero _ _ h1) (L.pow.ne_zero _ _ h2)), by
    rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, mul_zpow]⟩

theorem Section04_07_05.productPowerDerivativeLaw_real (E : HeadInterpretation ℝ) :
    ProductPowerDerivativeLaw (I := FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) fun _ _ _ => True := by
  intro y z d m t _ hd h
  refine hasDerivAt_pow_mul_pow_of_hasDerivAt_mul (InterpretationLaws.realWithHeads E) hd h fun u w h1 h2 => ?_
  by_cases hm : ∃ k : ℤ, m = k
  · exact mul_pow_of_int_exponent (InterpretationLaws.realWithHeads E) hm u w h1 h2
  · replace h1 : 0 < u := h1.resolve_right fun h => hm h.2
    replace h2 : 0 < w := h2.resolve_right fun h => hm h.2
    exact ⟨.inl (mul_pos h1 h2), Real.mul_rpow h1.le h2.le⟩

/-- Over ℂ, for an integer `m` or a differentiable `y`. -/
theorem Section04_07_05.productPowerDerivativeLaw_complex (E : HeadInterpretation ℂ) : ProductPowerDerivativeLaw (I := FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
    fun m y t => (∃ k : ℤ, m = k) ∨ DifferentiableAt ℂ y t := by
  intro y z d m t hC hd h
  have L := InterpretationLaws.complexWithHeads E
  rcases hC with hm | hy
  · exact hasDerivAt_pow_mul_pow_of_hasDerivAt_mul L hd h (mul_pow_of_int_exponent L hm)
  · have h0 : ∀ᶠ v in 𝓝 t, y v ≠ 0 := h.mono fun v hv => L.pow.ne_zero _ _ hv.1
    obtain ⟨h1, h2⟩ := h.self_of_nhds
    have y0 := h0.self_of_nhds
    have z0 := L.pow.ne_zero _ _ h2
    have hz : HasDerivAt z (d * (y t)⁻¹ + y t * z t * (-deriv y t / y t ^ 2)) t :=
      (hd.fun_mul (hy.hasDerivAt.fun_inv y0)).congr_of_eventuallyEq (h0.mono fun v hv => by field_simp)
    refine ((L.hasDerivAt_pow_comp hy.hasDerivAt (.inr (L.pow_succ_exponent h1).1)).fun_mul
      (L.hasDerivAt_pow_comp hz (.inr (L.pow_succ_exponent h2).1))).congr_deriv ?_
    rw [show m + 1 + -1 = m by ring, (L.pow_succ_exponent h1).2, (L.pow_succ_exponent h2).2]
    field_simp
    ring

theorem rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) {C : 𝕜 → (𝕜 → 𝕜) → 𝕜 → Prop} (hP : Section04_07_05.ProductPowerDerivativeLaw P C)
    {cs : List Condition} (hC : ∀ env, AllConditionsHold I P env cs → env "m" ≠ -1 ∧ ∀ t,
      (∀ᶠ v in 𝓝 t, I.ext.fnDefined "y" [v]) → C (env "m") (fun v => I.ext.fn "y" [v]) t) :
    AntiderivativeHoldsForAllExponents I P "x" cs rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm.body rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  rw [rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm] at hF ⊢
  read_powers at hF ⊢
  obtain ⟨m0, hc⟩ := hC env hc
  have m1 : env "m" + 1 ≠ 0 := fun h => m0 (by linear_combination h)
  have hz : ∀ v, P.powDefined (I.ext.fn "z" [v]) (env "n" + -1 * env "m") → P.powDefined (I.ext.fn "z" [v]) (env "n") →
      P.powDefined (I.ext.fn "z" [v]) (env "m") ∧ P.pow (I.ext.fn "z" [v]) (env "n") =
        P.pow (I.ext.fn "z" [v]) (env "n" + -1 * env "m") * P.pow (I.ext.fn "z" [v]) (env "m") := fun v h1 h2 => by
    have h3 := (L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (env "m") h2 h1 (by push_cast; ring)).1
    have h4 := (L.alg.add _ _ _ h1 h3).2
    rw [show env "n" + -1 * env "m" + env "m" = env "n" by ring] at h4
    exact ⟨h3, h4⟩
  have hd : HasDerivAt (fun v => I.ext.fn "y" [v] * I.ext.fn "z" [v]) (I.ext.bind ⟨"calculus1", "diff"⟩
      [fun v => I.ext.fn "y" [v] * I.ext.fn "z" [v]] [t]) t := by
    rw [rd.val]
    exact ((rd.dom _ _).1 hF.self_of_nhds.1.1.1.2).2.hasDerivAt
  have hp := hF.mono fun v hv => (⟨hv.1.2.2, (hz v hv.1.1.2.1.2 hv.2.2).1⟩ :
    P.powDefined (I.ext.fn "y" [v]) (env "m") ∧ P.powDefined (I.ext.fn "z" [v]) (env "m"))
  refine ⟨_, _, ((hP _ _ _ _ _ (hc t (hF.mono fun v hv => hv.1.2.1)) hd hp).const_mul (env "q")).mul_const
    (env "m" + 1)⁻¹, ?_, (hF.and hp).mono fun v ⟨hv, h1, h2⟩ => ⟨⟨⟨⟨hv.1.2.1, (L.pow_succ_exponent h1).1⟩, hv.2.1,
      (L.pow_succ_exponent h2).1⟩, m1⟩, by ring⟩⟩
  obtain ⟨⟨⟨-, ⟨-, a1⟩, a2⟩, -⟩, -, a3⟩ := hF.self_of_nhds
  rw [(hz t a1 a3).2]
  generalize P.pow (I.ext.fn "z" [t]) (env "n" + -1 * env "m") = W at *
  field_simp

theorem rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm.heads rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm.heads, Heads.derivative], fun E hE =>
    rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm.heads]) hE) (Section04_07_05.productPowerDerivativeLaw_real E) fun env hc => by
      rw [rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm] at hc
      read_powers at hc
      exact ⟨hc.1, fun _ _ => trivial⟩⟩

/-- The rule over ℂ. RUBI's rule only needs the derivative of `y z`. If `y` jumps, the result can jump although `y z`
does not: for `y = z = i` at some points and `y = z = -i` at the others, `y z = -1` and the integrand is 0, but
`y^(3/2) z^(3/2)` is `-i` or `i`. So `y` has to be differentiable, unless `m` is an integer. -/
theorem rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedFormDifferentiableFunction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedFormDifferentiableFunction.heads rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedFormDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedFormDifferentiableFunction.heads, Heads.derivative, Heads.differentiable], fun E hE =>
    rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedFormDifferentiableFunction.heads]) hE)
      (Section04_07_05.productPowerDerivativeLaw_complex E) fun env hc => by
      have rv := differentiableHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedFormDifferentiableFunction.heads]) hE
      simp only [rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedFormDifferentiableFunction] at hc
      read_powers at hc
      exact ⟨hc.1, fun t ht => hc.2.2.2.2.imp id fun h => (rv _).1 h.2 t ht⟩⟩

theorem rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm.heads rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm.heads, Heads.derivative], fun E hE =>
    rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm.heads]) hE)⟩

theorem rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm.heads rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm.heads, Heads.derivative], fun E hE =>
    rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm.heads]) hE)⟩

theorem rubi04_07_05Rule064DerivativeOverFunctionClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule064DerivativeOverFunctionClosedFormAbsoluteValueForm.heads rubi04_07_05Rule064DerivativeOverFunctionClosedFormAbsoluteValueForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule064DerivativeOverFunctionClosedFormAbsoluteValueForm.heads, Heads.derivative], fun E hE => by
    have rd := derivativeHeadHasItsMeaning_real (by simp [rubi04_07_05Rule064DerivativeOverFunctionClosedFormAbsoluteValueForm.heads]) hE
    refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
    simp only [rubi04_07_05Rule064DerivativeOverFunctionClosedFormAbsoluteValueForm] at hc hF ⊢
    read_powers at hc hF ⊢
    have k1 : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "y" [v]) ((FieldInterpretation.real.withHeadInterpretation E).ext.bind ⟨"calculus1", "diff"⟩ [fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "y" [v]] [v]) v :=
      hF.mono fun v hv => by
        rw [rd.val]
        exact ((rd.dom _ _).1 hv.1.2).2.hasDerivAt
    have h0 := hF.self_of_nhds.2.2
    refine ⟨_, _, ((Real.hasDerivAt_log (mul_ne_zero hc.2.2 h0)).comp t (k1.self_of_nhds.const_mul _)).const_mul (env "q"),
      ?_, hF.mono fun v hv => ?_⟩
    · have := hc.2.2
      field_simp
    · rw [ln_defined_abs_real, ln_abs_real]
      exact ⟨⟨⟨⟨hc.2.1, hv.2.1⟩, trivial⟩, mul_ne_zero hc.2.2 hv.2.2⟩, rfl⟩⟩

theorem rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction.heads rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction])
    (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction.heads, Heads.derivative, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_) fun E hE env hc t hF hC => ?_
  all_goals
    have L := InterpretationLaws.complexWithHeads E
    have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction.heads]) hE
    replace hc := L.allConditionsHold_of_conditions hc
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "y" [v]) ((FieldInterpretation.complex.withHeadInterpretation E).ext.bind ⟨"calculus1", "diff"⟩ [fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "y" [v]] [v]) v :=
      hF.mono fun v hv => by
        rw [rd.val]
        exact ((rd.dom _ _).1 hv.1.2).2.hasDerivAt
  · have rn := nonconstantHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction.heads]) hE
    obtain rfl := List.mem_singleton.1 he
    have hn : HasNonzeroDerivativeNear t fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "y" [v] := HasNonzeroDerivativeNear.of_not_eventually_const (k1.mono fun v hv => hv.differentiableAt)
      (by simpa using (rn _).1 hc.2.2.2 t (hF.mono fun v hv => by simpa using hv.2.1))
    refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, (hn.const_mul (c := (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "q"]) (by tauto)).congr fun v => ?_⟩
    · rw [show rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction.x = "x" from rfl]
      read_powers
      exact ⟨hc.2.1.1, hv.2.1⟩
    · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction.x = "x" from rfl]
      read_powers
  · replace hC := hC.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ hv _ (List.mem_singleton.2 rfl)
    read_powers at hC
    have h0 := hF.self_of_nhds.2.2
    have hk : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "q"] ≠ 0 := by tauto
    refine L.hasDerivAt_evalWithPowers_of_hasDerivAt (((Complex.hasDerivAt_log hC.self_of_nhds).comp t (k1.self_of_nhds.const_mul _)).const_mul (env "q"))
      ?_ (hF.mono fun v hv => ?_)
    · simp only [rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction]
      read_powers
      field_simp
    · simp only [rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction]
      read_powers
      exact ⟨⟨⟨hc.2.1.1, hv.2.1⟩, mul_ne_zero hk hv.2.2⟩, rfl⟩

theorem rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm.heads rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm.heads, Heads.derivative], fun E hE => by
    have rd := derivativeHeadHasItsMeaning_real (by simp [rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm.heads]) hE
    refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
    simp only [rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm] at hc hF ⊢
    read_powers at hc hF ⊢
    have k1 : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "y" [v] * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "w" [v]) ((FieldInterpretation.real.withHeadInterpretation E).ext.bind ⟨"calculus1", "diff"⟩ [fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "y" [v] * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "w" [v]] [v]) v :=
      hF.mono fun v hv => by
        rw [rd.val]
        exact ((rd.dom _ _).1 hv.1.2).2.hasDerivAt
    have h0 := hF.self_of_nhds.2.2
    refine ⟨_, _, ((Real.hasDerivAt_log (mul_ne_zero hc.2.2 h0)).comp t (k1.self_of_nhds.const_mul _)).const_mul (env "q"),
      ?_, hF.mono fun v hv => ?_⟩
    · have := hc.2.2
      field_simp
    · rw [ln_defined_abs_real, ln_abs_real]
      exact ⟨⟨⟨⟨hc.2.1, hv.2.1⟩, trivial⟩, mul_ne_zero hc.2.2 hv.2.2⟩, rfl⟩⟩

theorem rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction.heads rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction])
    (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction.heads, Heads.derivative, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_) fun E hE env hc t hF hC => ?_
  all_goals
    have L := InterpretationLaws.complexWithHeads E
    have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction.heads]) hE
    replace hc := L.allConditionsHold_of_conditions hc
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "y" [v] * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) ((FieldInterpretation.complex.withHeadInterpretation E).ext.bind ⟨"calculus1", "diff"⟩ [fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "y" [v] * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]] [v]) v :=
      hF.mono fun v hv => by
        rw [rd.val]
        exact ((rd.dom _ _).1 hv.1.2).2.hasDerivAt
  · have rn := nonconstantHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction.heads]) hE
    obtain rfl := List.mem_singleton.1 he
    have hn : HasNonzeroDerivativeNear t fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "y" [v] * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v] := HasNonzeroDerivativeNear.of_not_eventually_const (k1.mono fun v hv => hv.differentiableAt)
      (by simpa using (rn _).1 hc.2.2.2 t (hF.mono fun v hv => by simpa using hv.2.1))
    refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, (hn.const_mul (c := (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "q"]) (by tauto)).congr fun v => ?_⟩
    · rw [show rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction.x = "x" from rfl]
      read_powers
      exact ⟨hc.2.1.1, hv.2.1⟩
    · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction.x = "x" from rfl]
      read_powers
  · replace hC := hC.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ hv _ (List.mem_singleton.2 rfl)
    read_powers at hC
    have h0 := hF.self_of_nhds.2.2
    have hk : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "q"] ≠ 0 := by tauto
    refine L.hasDerivAt_evalWithPowers_of_hasDerivAt (((Complex.hasDerivAt_log hC.self_of_nhds).comp t (k1.self_of_nhds.const_mul _)).const_mul (env "q"))
      ?_ (hF.mono fun v hv => ?_)
    · simp only [rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction]
      read_powers
      field_simp
    · simp only [rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction]
      read_powers
      exact ⟨⟨⟨hc.2.1.1, hv.2.1⟩, mul_ne_zero hk hv.2.2⟩, rfl⟩

end

end OSR.Rubi
