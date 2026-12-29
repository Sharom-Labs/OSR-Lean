module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules009To014Part2
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Elliptic
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # The real elliptic integrals on the domain of the written path

The radicand at the endpoint alone does not determine the domain of the
real elliptic primitive. The cut expression `1 + 0 * result` checks
exactly its definedness, including the path from amplitude zero.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

/-- The written elliptic E formula on its real domain. -/
def rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath : CalculusRule :=
  { rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate with
    id := "integration.rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:8"
    offCutReal := [.app2 .add (.int 1) (.app2 .mul (.int 0) rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate.result)]
    conditions := [.gt (.var "a") (.int 0), .ne (.var "f") (.int 0)] }

/-- The written elliptic F formula on its real domain. -/
def rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath : CalculusRule :=
  { rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate with
    id := "integration.rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:12"
    offCutReal := [.app2 .add (.int 1) (.app2 .mul (.int 0) rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate.result)]
    conditions := [.gt (.var "a") (.int 0), .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath.heads : List HeadSemantics := [ellipticE]
noncomputable def rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath.heads : List HeadSemantics := [ellipticF]

private theorem antiderivative_on_written_domain {r : CalculusRule} {hs : List HeadSemantics}
    (hr : r.shape = .antideriv ∧ r.excluded = [] ∧ r.offCutReal = [.app2 .add (.int 1) (.app2 .mul (.int 0) r.result)])
    (hsup : AllHeadsHaveMeaning HeadSemantics.real hs)
    (h : ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs → ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) →
      ∃ s, ∀ᶠ v in 𝓝 s, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env r.x v) r.body ∧ DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
          (PowerExtension.realWithHeads E) (Function.update env r.x v) r.result)
    (hd : ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs → ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) →
      ∀ t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env r.x t) r.result →
      HasDerivAt (fun v => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env r.x v) r.result) (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
          (PowerExtension.realWithHeads E) (Function.update env r.x t) r.body) t) :
    r.HoldsOffAllCutsWithHeads hs .real := by
  obtain ⟨hshape, hex, hcut⟩ := hr
  refine ⟨hsup, fun E hE => ?_⟩
  rw [hcut]
  refine ⟨fun env hc _ => ?_, ?_⟩
  · obtain ⟨s, h⟩ := h E hE env hc
    refine ⟨s, h.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hv.1, ?_⟩⟩
    simpa [DefinedWithPowers, evalWithPowers] using hv.2
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers,
    CalculusRule.awayFromBranchCuts, hex, hshape]
  intro env hc t ht
  have hh := ht.mono fun v hv => ((definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv).2
  have hh' := hh.mono fun v hv => by simpa [DefinedWithPowers, evalWithPowers] using hv
  exact ⟨hh', by rw [evalWithPowers_undefinedOnBranchCutsOf]; exact hd E hE env hc t hh'.self_of_nhds⟩

private theorem elliptic_path_near_zero (e f m : ℝ) (hf : f ≠ 0) :
    ∃ s, ∀ᶠ v in 𝓝 s, RealEllipticDomain (e + f * v) m := by
  let s := -e / f
  have hs : e + f * s = 0 := by dsimp [s]; field_simp; ring
  have hφ : ContinuousAt (fun v : ℝ => e + f * v) s := by fun_prop
  have hr : ContinuousAt (fun v : ℝ => 1 - m * Real.sin (e + f * v) ^ 2) s := by fun_prop
  refine ⟨s, ?_⟩
  filter_upwards [hφ.eventually (Ioo_mem_nhds (show -(Real.pi / 2) < e + f * s by rw [hs]; linarith [Real.pi_pos])
    (show e + f * s < Real.pi / 2 by rw [hs]; linarith [Real.pi_pos])), hr.eventually (lt_mem_nhds (a := 0) (by simp [hs]))] with v hv hw
  exact realEllipticDomain_of_abs_le hv.1.le hv.2.le hw

private theorem scaled_sine_sqrt (a b φ : ℝ) (ha : 0 < a) (hφ : 0 ≤ 1 - (-(b * a⁻¹)) * Real.sin φ ^ 2) :
    0 ≤ a + b * Real.sin φ ^ 2 ∧ √(a + b * Real.sin φ ^ 2) = √a * √(1 - (-(b * a⁻¹)) * Real.sin φ ^ 2) := by
  have he : a * (1 - (-(b * a⁻¹)) * Real.sin φ ^ 2) = a + b * Real.sin φ ^ 2 := by field_simp; ring
  rw [← he, Real.sqrt_mul ha.le]
  exact ⟨mul_nonneg ha.le hφ, rfl⟩

set_option linter.unusedSimpArgs false in
theorem rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath_holds_real :
    rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath.HoldsForAllExponentsWithHeads
      rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine antiderivative_on_written_domain ⟨rfl, rfl, rfl⟩ ellipticE_allHeadsHaveMeaning_real ?_ ?_
  · intro E hE env hc
    have H := EllipticEHeadHasItsMeaning.real hE
    simp [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath,
      rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, H.dom, pow_defined_iff_real, realWithHeads_pow,
      Int.cast_ofNat, Real.rpow_two, -eventually_and] at hc ⊢
    norm_num [-eventually_and, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Real.rpow_neg_one, intValue?_eq_some_iff] at hc ⊢
    obtain ⟨s, ht⟩ := elliptic_path_near_zero (env "e") (env "f") (-(env "b" * (env "a")⁻¹)) hc.2
    refine ⟨s, ht.mono fun v hv => ?_⟩
    exact ⟨(scaled_sine_sqrt _ _ _ hc.1 hv.pos.le).1, ⟨hc.1.le, .inl hc.2⟩, .inl hc.1.ne', .inr hv⟩
  · intro E hE env hc t ht
    have H := EllipticEHeadHasItsMeaning.real hE
    simp [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath,
      rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, H.dom, H.val, realWithHeads_pow,
      Real.rpow_neg_one, Real.rpow_two] at hc ht ⊢
    norm_num [-eventually_and, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Real.rpow_neg_one, intValue?_eq_some_iff] at hc ht ⊢
    have h := (hasDerivAt_realEllipticE (env "e" + env "f" * t) (-(env "b" * (env "a")⁻¹))).comp t
      (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    refine (h.const_mul _).congr_deriv ?_
    change _ = √(env "a" + env "b" * Real.sin (env "e" + env "f" * t) ^ 2)
    rw [(scaled_sine_sqrt _ _ _ hc.1 ht.2.2.radicand_nonneg).2]
    field_simp [hc.2]

set_option linter.unusedSimpArgs false in
theorem rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath_holds_real :
    rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath.HoldsForAllExponentsWithHeads
      rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine antiderivative_on_written_domain ⟨rfl, rfl, rfl⟩ ellipticF_allHeadsHaveMeaning_real ?_ ?_
  · intro E hE env hc
    have H := EllipticFHeadHasItsMeaning.real hE
    simp [rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath,
      rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, H.dom, pow_defined_iff_real, realWithHeads_pow,
      Real.rpow_two, -eventually_and] at hc ⊢
    norm_num [-eventually_and, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Real.rpow_neg_one, intValue?_eq_some_iff] at hc ⊢
    obtain ⟨s, ht⟩ := elliptic_path_near_zero (env "e") (env "f") (-(env "b" * (env "a")⁻¹)) hc.2
    refine ⟨s, ht.mono fun v hv => ?_⟩
    obtain ⟨hr, he⟩ := scaled_sine_sqrt _ _ _ hc.1 hv.pos.le
    have hs : 0 < √(env "a") := Real.sqrt_pos.2 hc.1
    exact ⟨⟨hr, .inl (by rw [he]; exact mul_ne_zero hs.ne' (Real.sqrt_pos.2 hv.pos).ne')⟩,
      ⟨hc.1.le, .inl ⟨hs.ne', hc.2⟩⟩, .inl hc.1.ne', hv⟩
  · intro E hE env hc t ht
    have H := EllipticFHeadHasItsMeaning.real hE
    simp [rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath,
      rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, H.dom, H.val, realWithHeads_pow,
      Real.rpow_neg_one, Real.rpow_two] at hc ht ⊢
    norm_num [-eventually_and, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Real.rpow_neg_one, intValue?_eq_some_iff] at hc ht ⊢
    have h := (hasDerivAt_realEllipticF ht.2.2).comp t (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    refine (h.const_mul _).congr_deriv ?_
    change _ = (√(env "a" + env "b" * Real.sin (env "e" + env "f" * t) ^ 2))⁻¹
    rw [(scaled_sine_sqrt _ _ _ hc.1 ht.2.2.pos.le).2]
    simp only [mul_inv_rev, mul_one]
    field_simp [hc.2]

set_option linter.unusedSimpArgs false in
/-- At `a = 1`, `b = -2`, amplitude zero lies on the written path. -/
theorem rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath_instance_real :
    let E := HeadInterpretation.ofList [(ellipticE.sym, ellipticE.real.getD (.point (fun _ => 0) (fun _ => False)))]
    let env : String → ℝ := fun s => if s = "a" ∨ s = "f" then 1 else if s = "b" then -2 else 0
    let r := rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body ∧
      ∀ e ∈ r.offCutReal, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e ∧
        0 < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e := by
  norm_num [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath,
    rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, pow_defined_iff_real, realWithHeads_pow,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, RealPowerIsDefined, Real.rpow_two, Real.rpow_neg_one,
    HeadInterpretation.headDefined, HeadInterpretation.ofList, lookupMeaning, ellipticE, RealEllipticEDomain,
    RealEllipticDomain, intValue?_eq_some_iff]

set_option linter.unusedSimpArgs false in
/-- At `a = 1`, `b = -2`, amplitude zero lies on the written path. -/
theorem rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath_instance_real :
    let E := HeadInterpretation.ofList [(ellipticF.sym, ellipticF.real.getD (.point (fun _ => 0) (fun _ => False)))]
    let env : String → ℝ := fun s => if s = "a" ∨ s = "f" then 1 else if s = "b" then -2 else 0
    let r := rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body ∧
      ∀ e ∈ r.offCutReal, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e ∧
        0 < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e := by
  norm_num [rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath,
    rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, pow_defined_iff_real, realWithHeads_pow,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, RealPowerIsDefined, Real.rpow_two, Real.rpow_neg_one,
    HeadInterpretation.headDefined, HeadInterpretation.ofList, lookupMeaning, ellipticF, RealEllipticEDomain,
    RealEllipticDomain, intValue?_eq_some_iff]

end OSR.Rubi
