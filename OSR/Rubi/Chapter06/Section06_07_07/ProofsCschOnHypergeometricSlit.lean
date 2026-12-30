module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules021To022
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.Hypergeometric2F1Exp
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigSubstitution

@[expose] public section
noncomputable section

/-! The written csch primitive at every integer order on the hypergeometric slit. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

def cschGaussCutArgument : Expr :=
  .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp
    (.app2 .mul (.int 2) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))

/-- Use the literal argument cut in place of the nonpositive-order test. -/
def rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit : CalculusRule := { rubi06_07_07Rule022ExpTimesCschPowerClosedForm with
  id := "integration.rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:20"
  offCutComplex := [cschGaussCutArgument]
  offCutReal := [cschGaussCutArgument]
  conditions := [.int (.var "n"),
    .ne (.var "e") (.int 0),
    .or (.nint (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))) (.gt (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.int 0))] }

noncomputable def rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.heads : List HeadSemantics := rubi06_07_07Rule022ExpTimesCschPowerClosedForm.heads

private theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (C : TrigAndExpLaws I)
    (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    ∀ env : String → 𝕜, (∀ c ∈ rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.conditions, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.body ∧
        Off (I.exp (2 * (env "d" + env "e" * v)))) →
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.result)
        (evalWithPowers I P (Function.update env "x" t) rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.body) t := by
  intro env hcs' t hF
  simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one, -eventually_and] at hcs' hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n"
      = n at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by assumption
  have he : e ≠ 0 := by assumption
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hB : ((I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      ∀ x : ℤ, ¬j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹) = x) ∨
      (I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      I.lt 0 (j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) := by assumption
  have lF : I.lnDefined Fb := hB.elim (fun h => h.1.1) fun h => h.1.1
  have hκ : ¬IsNonpositiveInteger (j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) :=
    hB.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h.2) fun h => H.pos _ h.2
  clear hB
  have e1 : e * j + b * c * I.ln Fb =
      (j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) * (2 * (e)) := by
    field_simp
  have hD : e * j + b * c * I.ln Fb ≠ 0 := by
    rw [e1]
    exact mul_ne_zero (fun h => hκ ⟨0, by rw [h]; simp⟩) (mul_ne_zero h20 he)
  have hw : HasDerivAt (fun v => (d + e * v)) (e) t := by
    simpa using (((hasDerivAt_id' t).const_mul e).const_add (d))
  have hcut : ∀ᶠ v in 𝓝 t, Off (1 * I.exp (2 * (d + e * v))) :=
    hF.mono fun v hv => by simpa only [one_mul] using hv.2
  have h := (H.hasDerivAt_exp_mul_pow_mul_hypergeometric_on_domain A C (t := t) (w := fun v => d + e * v) (σ := 1) (a := a) (b := b) (c := c)
    (γ := 1 + j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) hκ (.inl hcut.self_of_nhds) (by ring) hw lF e1).const_mul
      (P.pow (-2 : 𝕜) j * (e * j + b * c * I.ln Fb)⁻¹)
  refine ⟨(hF.and hcut).mono (fun v hv => ?_), ?_⟩
  · refine ⟨⟨⟨K.int_defined _ _ (neg_ne_zero.2 h20), hv.1.1.1⟩, lF, .inl hD⟩, ⟨lF, .inl he⟩,
      .inl ⟨by ring, hκ, .inl (by simpa only [one_mul] using hv.2)⟩⟩
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have E0 := C.exp_ne ((d + e * t))
    have e3 : I.exp (2 * ((d + e * t))) = I.exp ((d + e * t)) ^ 2 := by rw [two_mul, C.exp_add, sq]
    rw [K.pow_int, K.pow_int, ← Int.cast_neg, K.pow_int, C.csch_eq, C.sinh_exp, e3, ex, ← e1]
    rw [sub_eq_add_neg (I.exp _), inv_half_sub_inv_zpow E0, one_mul]
    field_simp
  · dsimp only
    ring_nf


private theorem csch_slit_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin _ (PowerExtension.complexWithHeads E) "x" rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.conditions
      rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.body rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have hef : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
  refine ⟨.of_forall fun v => by simp [cschGaussCutArgument, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers], ?_⟩
  have h : HasNonzeroDerivativeNear t _ := hasNonzeroDerivativeNear_of_hasDerivAt (t := t) (fun v =>
    (((((hasDerivAt_id v).const_mul (env "e")).const_add (env "d")).const_mul 2).cexp.const_mul (-1)).const_add 1)
    (.of_forall fun v => by simp [hef, Complex.exp_ne_zero])
  refine h.congr_near (.of_forall fun v => ?_)
  simp only [evalWithPowers, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, id]
  norm_num [cschGaussCutArgument, evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]

theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.heads rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit .complex :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => by
    refine ⟨csch_slit_thin E, ?_⟩
    refine antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane (fun env hc t hF => ?_)
    refine rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (PowerAlgebraLaws.complex_with_heads E) (Hypergeometric2F1DerivativeLaws.complex
        (by simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.heads, rubi06_07_07Rule022ExpTimesCschPowerClosedForm.heads]) hE)
      (TrigAndExpLaws.complexWithHeads E) (fun k u => Complex.exp_int_mul u k) env hc t
      (hF.mono fun v hv => ⟨hv.1, ?_⟩)
    have hh := (hv.2 _ (List.mem_singleton_self _)).2
    simpa [evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      cschGaussCutArgument, CalculusRule.awayFromBranchCuts, rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit,
      rubi06_07_07Rule022ExpTimesCschPowerClosedForm, sub_eq_add_neg] using hh⟩

theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit_holds_complex :
    rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.HoldsForAllExponentsWithHeads rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit_holds_off_all_cuts (by decide) (.inl (by decide)) (by decide)

/-- Every real affine phase with nonzero slope has a negative-phase chart. -/
theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit_holds_real :
    rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.HoldsForAllExponentsWithHeads rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.heads .real :=
  .of_off_all_cuts_real <| by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc _
    have hn := hc _ (List.mem_of_getElem? (i := 0) rfl)
    have he := hc _ (List.mem_of_getElem? (i := 1) rfl)
    have hl := hc _ (List.mem_of_getElem? (i := 2) rfl)
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff] at hn he hl
    have hF : 0 < env "F" := hl.elim (fun h => h.1.1) (fun h => h.1.1)
    let t := (-1 - env "d") / env "e"
    have ht : env "d" + env "e" * t = -1 := by dsimp [t]; field_simp; ring
    have hc : Continuous (fun v : ℝ => env "d" + env "e" * v) := by fun_prop
    refine ⟨t, ?_⟩
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by rw [ht]; norm_num : env "d" + env "e" * t < 0))] with v hv
    have hS : Real.sinh (env "d" + env "e" * v) < 0 := Real.sinh_neg_iff.mpr hv
    have hF' : (env "d" + env "e" * v) ≠ 0 := ne_of_lt hv
    refine (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩

    · simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, cschGaussCutArgument, CalculusRule.awayFromBranchCuts,
        definedWithPowers_undefinedOnBranchCutsOf_real, DefinedWithPowers, evalWithPowers, Function.update,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        PowerExtension.real, intValue?_eq_some_iff, RealFunctions.csch, hS.ne, hF', hF, hn]
    · intro w hw
      obtain rfl := List.mem_singleton.1 hw
      simp [cschGaussCutArgument, DefinedWithPowers, evalWithPowers, Function.update,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit,
        rubi06_07_07Rule022ExpTimesCschPowerClosedForm, hv]
      linarith

  · refine antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf
      (Off := (0 < ·)) (fun _ => or_iff_left fun h => h.2.elim one_half_ne_int) (fun env hc t hF => ?_)
    refine rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (PowerAlgebraLaws.real_with_heads E) (Hypergeometric2F1DerivativeLaws.real
        (by simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit.heads, rubi06_07_07Rule022ExpTimesCschPowerClosedForm.heads]) hE)
      (TrigAndExpLaws.realWithHeads E) (fun k u => show Real.exp (k * u) = Real.exp u ^ k by rw [mul_comm, Real.exp_mul, Real.rpow_intCast]) env hc t
      (hF.mono fun v hv => ⟨hv.1, ?_⟩)
    have hh := (hv.2 _ (List.mem_singleton_self _)).2
    simp [cschGaussCutArgument, evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      CalculusRule.awayFromBranchCuts, rubi06_07_07Rule022ExpTimesCschPowerClosedFormOnHypergeometricSlit, rubi06_07_07Rule022ExpTimesCschPowerClosedForm] at hh
    exact Real.exp_lt_one_iff.mpr hh


end
end OSR.Rubi
