module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.ProofsRules005To009WithPowersOfXBySubstitution
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.RewrittenIntegrand
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Monomial coordinates without exponent selection -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

def rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions : CalculusRule := { rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate with
  id := "integration.rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:5"
  offCutComplex := rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution.offCutComplex
  conditions := [.ne (.var "n") (.int 0)] }

theorem rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions.conditions
      rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions.body rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions.result
      rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions.integrals rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions.substs := by
  intro env hcs t hF
  simp [rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions, rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF

  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n) ^ 2 = 0 ∨ P.powDefined (1 + (c * P.pow x n) ^ 2)
    (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), I.arctanDefined (c * x) :=
    ((hasDerivAt_id' (P.pow t n)).const_mul _).continuousAt.eventually
      (atc.nhds _ hbb.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.arctan (c * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * x) (atc.arctan _ hbb.self_of_nhds)
      ((hasDerivAt_id' (P.pow t n)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds ((al.ne_zero _ _ hba.self_of_nhds) : P.pow t n ≠ 0))
      fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hba hbb hbc hbd hbbi h1
  generalize P.pow (a + b * I.arctan (c * P.pow t n)) p = W1 at *
  generalize I.arctan (c * P.pow t n) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (c * W2) ^ 2 = 1 + c ^ 2 * W2 ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * W2 ^ 2 = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

def rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions.heads rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions.heads],
    fun E _ => rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions.heads rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions.heads])
    (fun E _ => branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "c" (branchCutsAreThin_of_moves (by decide))
      fun env h0 _ v hv e he => by
      have hx : rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions.x = "x" := rfl
      obtain rfl := List.mem_singleton.1 he
      refine ⟨definedWithPowers_one_add_sq ((definedWithPowers_of_containsSubterm rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions.body
        (e := (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (by decide)).1 hv), ?_⟩
      simp [evalWithPowers, hx, h0, (PowerDerivativeLaws.complexWithHeads E).pow_two])
    fun E _ => rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
      (ArctanDerivativeLaws.complex_away_from_log_cut E) (PowerAlgebraLaws.complex_away_from_log_cut E)

def rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions : CalculusRule := { rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate with
  id := "integration.rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:6"
  offCutComplex := rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution.offCutComplex
  conditions := [.ne (.var "n") (.int 0)] }

theorem rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions.conditions
      rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions.body rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions.result
      rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions.integrals rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions.substs := by
  intro env hcs t hF
  simp [rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions, rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF

  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n)⁻¹ ^ 2 = 0 ∨ P.powDefined
    (1 + (c * P.pow x n)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), ¬c = 0 ∧ ¬x = 0 ∨ P.powDefined (c * x) (-1) :=
    Filter.Eventually.mono (Filter.Eventually.and (Filter.Eventually.of_forall fun _ => hbba0)
      (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0))) fun _ hw => Or.inl hw
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.arctanDefined ((c * x)⁻¹) :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind)).continuousAt.eventually
      (atc.nhds _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.arctan ((c * x)⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => (c * x)⁻¹) (atc.arctan _ hbc.self_of_nhds)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind))).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0)) fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbe hbci h1
  generalize P.pow (a + b * I.arctan ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.arctan ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (c * W2)⁻¹ ^ 2 = (1 + c ^ 2 * W2 ^ 2) * ((c * W2) ^ 2)⁻¹ := by field_simp; ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * W2 ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * W2 ^ 2 = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

def rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions.heads rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions.heads],
    fun E _ => rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions.heads rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions.heads])
    (fun E _ => branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "c" (branchCutsAreThin_of_moves (by decide))
      fun env h0 _ v hv e he => by
      have hx : rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions.x = "x" := rfl
      have h1 := ((definedWithPowers_of_containsSubterm rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions.body
        (e := (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))) (by decide)).1 hv).2.2
      simp only [evalWithPowers, hx, Function.update_of_ne (by decide : "c" ≠ "x"), h0, zero_mul] at h1
      exact absurd rfl ((PowerDerivativeLaws.complexWithHeads E).ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using h1)))
    fun E _ => rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
      (ArctanDerivativeLaws.complex_away_from_log_cut E) (PowerAlgebraLaws.complex_away_from_log_cut E)

def rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingWithDenominatorConditions : CalculusRule := { rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting with
  id := "integration.rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:13"
  conditions := [.ne (.var "c") (.int 0)] }

theorem rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingWithDenominatorConditions_holds_of_laws {I : FieldInterpretation 𝕜} {P : PowerExtension I} [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingWithDenominatorConditions.conditions
      rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingWithDenominatorConditions.body rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingWithDenominatorConditions.result rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingWithDenominatorConditions.integrals :=
  L.reduction_holds_of_rewritten_integrand (by decide) fun env hc t ht => by
    simp only [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingWithDenominatorConditions, rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting] at hc ht ⊢
    read_rule at hc ht ⊢
    have hx : P.powDefined t (env "n") := by tauto
    obtain ⟨d1, e1⟩ := pow_neg_mul_inv_eq_inv_mul_pow (c := env "c") L hx
    have h0 := inv_ne_zero (mul_ne_zero hc (L.alg.ne_zero _ _ hx))
    rw [e1, inv_inv]
    exact ⟨by tauto, rfl⟩

theorem rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingWithDenominatorConditions_holds_real :
    rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingWithDenominatorConditions_holds_of_laws (.real)

theorem rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingWithDenominatorConditions_holds_complex :
    rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingWithDenominatorConditions_holds_of_laws (.complex)

end OSR.Rubi
