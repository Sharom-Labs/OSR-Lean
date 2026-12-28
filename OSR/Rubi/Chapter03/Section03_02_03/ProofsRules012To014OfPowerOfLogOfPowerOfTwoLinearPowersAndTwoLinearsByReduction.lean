module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRules012To022
public import OSR.Toolkit.PolyLog
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.3: proofs (core v2 layout, docs/core-v2.md)

By parts, with `Liₖ(g (a + b x)/(c + d x))` and a power of a logarithm, over ℝ. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

private theorem polylog_mobius_parts_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (L : LogDerivativeLaws I) (pl :
    PolyLogDerivativeLaws I Lis DLis) (hlD : ∀ z, I.lnDefined z → 1 - z ∈ DLis)
    (cs : List Condition) (hc : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
      (env "b" * env "c" + -(env "a" * env "d") ≠ 0) ∧ env "p" + env "q" = 0) :
    ReductionHoldsForAllExponents I P "x" cs rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.body rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.result rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.integrals := by
  intro env hcs t hF
  have hguard := hc env hcs
  clear hcs hc
  simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    I.toInt?_eq, K.pow_neg_one] at hF ⊢
  generalize env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "e" =
      e, env "f" = f, env "p" = p, env "q" = q, env "r" = r, env "s" = s at *
  casesm* _ ∧ _
  have hdet : b * c + -(a * d) ≠ 0 := ‹_›
  have hu : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) p := ‹_›
  have hw : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) q := ‹_›
  have hr : ∀ᶠ x in 𝓝 t, P.powDefined (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r := ‹_›
  have hl : ∀ᶠ x in 𝓝 t,
      I.lnDefined (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) := ‹_›
  have hs : ∀ᶠ x in 𝓝 t,
      P.powDefined (I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r)) s := ‹_›
  have hs' := eventually_pow_defined_of_int_shift K (-1) hs (p := s + -1) (by push_cast; rfl)
  have hu0 := K.ne_zero _ _ hu.self_of_nhds
  have hw0 := K.ne_zero _ _ hw.self_of_nhds
  have hR0 := K.ne_zero _ _ hr.self_of_nhds
  have hp1 := A.ne_zero _ _ hu.self_of_nhds
  have hp2 := A.ne_zero _ _ hw.self_of_nhds
  have hp3 := A.ne_zero _ _ hr.self_of_nhds
  have he0 := left_ne_zero_of_mul (L.ln_ne _ hl.self_of_nhds)
  have hf0 := left_ne_zero_of_mul (left_ne_zero_of_mul hR0)
  have hqp : q = -p := by linear_combination ‹p + q = 0›
  have D1 := (((K.hasDerivAt_comp_div (f := fun v => a + b * v) hu.self_of_nhds
    (hasDerivAt_const_add_const_mul_id a b t)).const_mul f).fun_mul (K.hasDerivAt_comp_div (f := fun v => c + d * v)
      hw.self_of_nhds (hasDerivAt_const_add_const_mul_id c d t)))
  have D2 := (L.ln _ hl.self_of_nhds).comp t ((K.hasDerivAt_comp_div
    (f := fun v => f * P.pow (a + b * v) p * P.pow (c + d * v) q) hr.self_of_nhds D1).const_mul e)
  have D3 : HasDerivAt
      (fun v => I.ln (e * P.pow (f * P.pow (a + b * v) p * P.pow (c + d * v) q) r))
      (r * p * (b * c + -(a * d)) * ((c + d * t)⁻¹ * (a + b * t)⁻¹)) t := by
    refine D2.congr_deriv ?_
    generalize P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r = v3 at *
    generalize P.pow (a + b * t) p = v1 at *
    generalize P.pow (c + d * t) q = v2 at *
    rw [hqp]
    field_simp [hu0, hw0, hp1, hp2, hp3, he0, hf0]
    ring_nf
    have hW : t * d + c ≠ 0 := by simpa [add_comm, mul_comm] using hw0
    linear_combination -r * p * b * (mul_inv_cancel₀ hW)
  have D4 := K.hasDerivAt_comp
    (f := fun v => I.ln (e * P.pow (f * P.pow (a + b * v) p * P.pow (c + d * v) q) r))
    hs.self_of_nhds D3
  have D5 : HasDerivAt (fun v => (a + b * v) * (c + d * v)⁻¹)
      ((b * c + -(a * d)) * ((c + d * t) ^ 2)⁻¹) t := by
    refine ((hasDerivAt_const_add_const_mul_id a b t).fun_mul
      ((hasDerivAt_const_add_const_mul_id c d t).fun_inv hw0)).congr_deriv ?_
    field_simp
    ring
  have hD : ∀ᶠ x in 𝓝 t, -(g * (a + b * x) * (c + d * x)⁻¹) ∈ DLis :=
    ‹∀ᶠ x in 𝓝 t, I.lnDefined (1 + g * (a + b * x) * (c + d * x)⁻¹)›.mono fun x h => by
      simpa using hlD _ h
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have hL := pl.hasDerivAt_const_mul_comp (c := -g) (s := 1) (g := fun v => (a + b * v) * (c + d * v)⁻¹)
    (by simpa [mul_assoc] using hD.self_of_nhds) (mul_ne_zero hu0 (inv_ne_zero hw0)) D5
  simp only [neg_mul, ← mul_assoc] at hL
  rw [one_add_one_eq_two, pl.one _ hD.self_of_nhds, sub_neg_eq_add] at hL
  refine ((((hL.const_mul h).fun_mul D4).mul_const (b * c + -(a * d))⁻¹).fun_neg.fun_add
    (H1.const_mul (h * p * r * s))).congr_deriv ?_
  rw [sub_eq_add_neg s 1]
  field_simp
  ring

/-- RUBI 3.2.3 #17, in any interpretation with these laws. -/
theorem rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (L : LogDerivativeLaws I) (pl :
    PolyLogDerivativeLaws I Lis DLis) (hlD : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.conditions rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.body rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.result rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.integrals :=
  polylog_mobius_parts_of_laws K A L pl hlD _ fun env hcs => by
    refine ⟨?_, ?_⟩
    · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs _ (List.mem_cons_self ..)
    · have h := hcs (.eq (.app2 .add (.var "p") (.var "q")) (.int 0)) (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction])
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h

/-- RUBI 3.2.3 #17, over ℝ. -/
theorem rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads, Heads.polyLog],
    fun E hE => rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads])))
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

/-- RUBI 3.2.3 #19, in any interpretation with these laws. -/
theorem rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (L : LogDerivativeLaws I) (pl :
    PolyLogDerivativeLaws I Lis DLis) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.conditions rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.body rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.result rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.integrals := by
  intro env hcs t hF
  simp [rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "g" =
      g, env "e" = e, env "f" = f, env "p" = p, env "q" = q, env "r" = r, env "s" = s at *
  casesm* _ ∧ _
  have hdet : b * c + -(a * d) ≠ 0 := ‹_›
  have hu : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) p := ‹_›
  have hw : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) q := ‹_›
  have hr : ∀ᶠ x in 𝓝 t, P.powDefined (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r := ‹_›
  have hl : ∀ᶠ x in 𝓝 t,
      I.lnDefined (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) := ‹_›
  have hs : ∀ᶠ x in 𝓝 t,
      P.powDefined (I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r)) s := ‹_›
  have hs' := eventually_pow_defined_of_int_shift K (-1) hs (p := s + -1) (by push_cast; rfl)
  have hu0 := K.ne_zero _ _ hu.self_of_nhds
  have hw0 := K.ne_zero _ _ hw.self_of_nhds
  have hR0 := K.ne_zero _ _ hr.self_of_nhds
  have hp1 := A.ne_zero _ _ hu.self_of_nhds
  have hp2 := A.ne_zero _ _ hw.self_of_nhds
  have hp3 := A.ne_zero _ _ hr.self_of_nhds
  have he0 := left_ne_zero_of_mul (L.ln_ne _ hl.self_of_nhds)
  have hf0 := left_ne_zero_of_mul (left_ne_zero_of_mul hR0)
  have hqp : q = -p := by linear_combination ‹p + q = 0›
  have D1 := (((K.hasDerivAt_comp_div (f := fun v => a + b * v) hu.self_of_nhds
    (hasDerivAt_const_add_const_mul_id a b t)).const_mul f).fun_mul (K.hasDerivAt_comp_div (f := fun v => c + d * v)
      hw.self_of_nhds (hasDerivAt_const_add_const_mul_id c d t)))
  have D2 := (L.ln _ hl.self_of_nhds).comp t ((K.hasDerivAt_comp_div
    (f := fun v => f * P.pow (a + b * v) p * P.pow (c + d * v) q) hr.self_of_nhds D1).const_mul e)
  have D3 : HasDerivAt
      (fun v => I.ln (e * P.pow (f * P.pow (a + b * v) p * P.pow (c + d * v) q) r))
      (r * p * (b * c + -(a * d)) * ((c + d * t)⁻¹ * (a + b * t)⁻¹)) t := by
    refine D2.congr_deriv ?_
    generalize P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r = v3 at *
    generalize P.pow (a + b * t) p = v1 at *
    generalize P.pow (c + d * t) q = v2 at *
    rw [hqp]
    have h9 := mul_inv_cancel₀ hw0
    field_simp
    linear_combination -b * h9
  have D4 := K.hasDerivAt_comp
    (f := fun v => I.ln (e * P.pow (f * P.pow (a + b * v) p * P.pow (c + d * v) q) r))
    hs.self_of_nhds D3
  have D5 : HasDerivAt (fun v => (a + b * v) * (c + d * v)⁻¹)
      ((b * c + -(a * d)) * ((c + d * t) ^ 2)⁻¹) t := by
    refine ((hasDerivAt_const_add_const_mul_id a b t).fun_mul
      ((hasDerivAt_const_add_const_mul_id c d t).fun_inv hw0)).congr_deriv ?_
    field_simp
    ring
  have hD : ∀ᶠ x in 𝓝 t, g * (a + b * x) * (c + d * x)⁻¹ ∈ DLis := ‹_›
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have hL := pl.hasDerivAt_const_mul_comp (c := g) (s := n) (g := fun v => (a + b * v) * (c + d * v)⁻¹)
    (by simpa [mul_assoc] using hD.self_of_nhds) (mul_ne_zero hu0 (inv_ne_zero hw0)) D5
  simp only [← mul_assoc] at hL
  refine ((((hL.const_mul h).fun_mul D4).mul_const (b * c + -(a * d))⁻¹).fun_add
    ((H1.const_mul (h * p * r * s)).fun_neg)).congr_deriv ?_
  rw [sub_eq_add_neg s 1]
  field_simp
  ring

/-- RUBI 3.2.3 #19, over ℝ. -/
theorem rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads, Heads.polyLog],
    fun E hE => rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads])))⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction` over ℂ, off the branch cuts. -/
theorem rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads, Heads.polyLog])
    (fun E _ => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hcs t hF e he => by
      have hf := ne_zero_of_conditionHoldsWithPowers hcs "f" (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction])
      have hg := ne_zero_of_conditionHoldsWithPowers hcs "g" (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction])
      have hp := ne_zero_of_conditionHoldsWithPowers hcs "p" (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction])
      have hr := ne_zero_of_conditionHoldsWithPowers hcs "r" (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction])
      have he' := ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction])
      have hD : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
        have := hcs (rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.conditions[0]) (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction])
        simpa [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using this
      have hpq : env "p" + env "q" = 0 := by
        have := hcs (.eq (.app2 .add (.var "p") (.var "q")) (.int 0)) (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction])
        simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using this
      rcases List.mem_pair.1 he with rfl | rfl
      · refine (((HasNonzeroDerivativeNear.mul_inv_linear hD (by simpa [evalWithPowers] using (ne_zero_of_definedWithPowers_inv
          (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (hF _ (by decide))))).const_mul hg).const_add 1).congr fun v => ?_
        simp [evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one, mul_assoc]
      · exact ((((HasNonzeroDerivativeNear.moebius_pow hD hpq hp
          (by simpa [evalWithPowers] using (pow_defined_of_definedWithPowers (n := "p") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (by decide) (hF _ (by decide))))
          (by simpa [evalWithPowers] using (pow_defined_of_definedWithPowers (n := "q") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (by decide) (hF _ (by decide))))).const_mul hf).pow hr
          (by simpa [evalWithPowers, PowerExtension.complexWithHeads, mul_assoc] using
            (pow_defined_of_definedWithPowers (n := "r") (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (by decide) (hF _ (by decide))))).const_mul he').congr fun v => by
            simp [evalWithPowers, PowerExtension.complexWithHeads, mul_assoc])
    fun E hE => rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (LogDerivativeLaws.complex_away_from_log_cut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads]))) one_sub_mem_polyLogPlane

/-- `rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction` over ℂ, off the branch cuts. -/
theorem rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads, Heads.polyLog])
    (fun E _ => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have hf := ne_zero_of_conditionHoldsWithPowers hcs "f" (by simp [rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction])
      have hp := ne_zero_of_conditionHoldsWithPowers hcs "p" (by simp [rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction])
      have hr := ne_zero_of_conditionHoldsWithPowers hcs "r" (by simp [rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction])
      have he' := ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction])
      have hD : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
        have := hcs (rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.conditions[0]) (by simp [rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction])
        simpa [rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using this
      have hpq : env "p" + env "q" = 0 := by
        have := hcs (.eq (.app2 .add (.var "p") (.var "q")) (.int 0)) (by simp [rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction])
        simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using this
      exact ((((HasNonzeroDerivativeNear.moebius_pow hD hpq hp
          (by simpa [evalWithPowers] using (pow_defined_of_definedWithPowers (n := "p") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (by decide) (hF _ (by decide))))
          (by simpa [evalWithPowers] using (pow_defined_of_definedWithPowers (n := "q") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (by decide) (hF _ (by decide))))).const_mul hf).pow hr
          (by simpa [evalWithPowers, PowerExtension.complexWithHeads, mul_assoc] using
            (pow_defined_of_definedWithPowers (n := "r") (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (by decide) (hF _ (by decide))))).const_mul he').congr fun v => by
            simp [evalWithPowers, PowerExtension.complexWithHeads, mul_assoc])
    fun E hE => rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (LogDerivativeLaws.complex_away_from_log_cut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_02_03Rule014PolylogOfQuotientOfLinearByLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads])))

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The balance makes the logarithmic derivative proportional to the Möbius derivative. -/
def rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMobiusBalance : CalculusRule :=
  { rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction with
    id := "integration.rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMobiusBalance"
    legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:17"
    description := "Reduce the Möbius logarithm with its written determinant and exponent balance"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.var "p") (.var "q")) (.int 0)] }

noncomputable def rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMobiusBalance.heads : List HeadSemantics := rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads

theorem rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMobiusBalance_holds_real :
    rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMobiusBalance.HoldsForAllExponentsWithHeads rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMobiusBalance.heads .real :=
  ⟨rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_real.1, fun E hE =>
    polylog_mobius_parts_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (LogDerivativeLaws.real_with_heads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMobiusBalance.heads, rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads])))
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz]) _ fun env hcs => by
        refine ⟨?_, ?_⟩
        · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs _ (List.mem_cons_self ..)
        · have h := hcs (.eq (.app2 .add (.var "p") (.var "q")) (.int 0)) (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMobiusBalance])
          simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h⟩

/-- On the complex chart, a nonconstant nested logarithm gives a thin cut. -/
def rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments : CalculusRule :=
  { rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction with
    id := "integration.rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments"
    legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:17"
    description := "Reduce the Möbius logarithm of arbitrary order on a moving chart"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.var "p") (.var "q")) (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "r") (.int 0)] }

noncomputable def rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments.heads : List HeadSemantics := rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads

theorem rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments.heads rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_complex.1
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane (x := "x") fun env hcs t hbody e he => by
      have hF (z : Expr) (hz : containsSubterm z rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments.body = true) :=
        hbody.mono fun _ hv => (definedWithPowers_of_containsSubterm _ hz).1 hv
      have hes : _ := he
      refine ⟨hF e (?_), ?_⟩
      · rcases List.mem_pair.1 hes with rfl | rfl <;> decide
      have hp := ne_zero_of_conditionHoldsWithPowers hcs "p" (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments])
      have hr := ne_zero_of_conditionHoldsWithPowers hcs "r" (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments])
      have hD : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
        have := hcs (rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments.conditions[0]) (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments])
        simpa [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using this
      have hpq : env "p" + env "q" = 0 := by
        have := hcs (.eq (.app2 .add (.var "p") (.var "q")) (.int 0)) (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments])
        simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using this
      rcases List.mem_pair.1 he with rfl | rfl
      · by_cases hg : env "g" = 0
        · exact Or.inr (.of_forall fun v => by simp [evalWithPowers, hg])
        refine Or.inl ((((HasNonzeroDerivativeNear.mul_inv_linear hD (by simpa [evalWithPowers] using (ne_zero_of_definedWithPowers_inv
          (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (hF _ (by decide))))).const_mul hg).const_add 1).congr fun v => ?_)
        simp [evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one, mul_assoc]
      · let B : Expr := .app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))
          (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))
        have hB : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined
            (env "f" * (env "a" + env "b" * v) ^ env "p" * (env "c" + env "d" * v) ^ env "q") (env "r") := by
          simpa [B, evalWithPowers, PowerExtension.complexWithHeads] using
            pow_defined_of_definedWithPowers (n := "r") B (by decide) (hF _ (by decide))
        have hf := left_ne_zero_of_mul (left_ne_zero_of_mul ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ hB.self_of_nhds))
        have hlog := hF (.app1 .ln (.app2 .mul (.var "e") (.pow B (.var "r")))) (by decide)
        have he' : env "e" ≠ 0 := by
          simpa [evalWithPowers] using left_ne_zero_of_mul hlog.self_of_nhds.2
        exact Or.inl (((((HasNonzeroDerivativeNear.moebius_pow hD hpq hp
          (by simpa [evalWithPowers] using (pow_defined_of_definedWithPowers (n := "p") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (by decide) (hF _ (by decide))))
          (by simpa [evalWithPowers] using (pow_defined_of_definedWithPowers (n := "q") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (by decide) (hF _ (by decide))))).const_mul hf).pow hr (by simpa [PowerExtension.complexWithHeads, mul_assoc] using hB)).const_mul he').congr fun v => by
            simp [evalWithPowers, PowerExtension.complexWithHeads, mul_assoc]))
    fun E hE => polylog_mobius_parts_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (LogDerivativeLaws.complex_away_from_log_cut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments.heads, rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.heads]))) one_sub_mem_polyLogPlane _ fun env hcs => by
        refine ⟨?_, ?_⟩
        · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs _ (List.mem_cons_self ..)
        · have h := hcs (.eq (.app2 .add (.var "p") (.var "q")) (.int 0)) (by simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments])
          simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h

/-- Zero first slope and a negative logarithm order on a real chart. -/
def realMobiusPartsSample (s : String) : ℝ :=
  if s = "e" then Real.exp 1 else if s = "b" ∨ s = "p" ∨ s = "q" ∨ s = "r" ∨ s = "g" then 0
  else if s = "s" then -(1/2) else 1

theorem rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMobiusBalance_instance :
    ∃ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMobiusBalance.heads ∧
      (∀ c ∈ rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMobiusBalance.conditions, ConditionHoldsWithPowers
        (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) realMobiusPartsSample c) ∧
      ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update realMobiusPartsSample "x" x) rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMobiusBalance.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMobiusBalance_holds_real.1
  refine ⟨E, hE, ?_, ?_⟩
  · intro c hc
    rcases List.mem_pair.1 hc with rfl | rfl <;>
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, realMobiusPartsSample]
  · filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    change -1 < x at hx
    have hl : 0 < 1 + x := by linarith
    norm_num [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMobiusBalance, rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction, realMobiusPartsSample,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      PowerExtension.realWithHeads, Real.rpow_zero, Real.exp_pos, Real.log_exp, hl, ne_of_gt hl]

/-- Both arguments move even if the first slope is zero. -/
def complexMobiusPartsSample (s : String) : ℂ :=
  if s = "e" then 2 else if s = "b" then 0 else if s = "q" ∨ s = "s" then -1 else 1

theorem rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments_instance :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments.heads ∧
      (∀ c ∈ rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments.conditions, ConditionHoldsWithPrincipalValues
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex complexMobiusPartsSample c) ∧
      ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments.varyingVariables (Function.update complexMobiusPartsSample "x" x) rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments_holds_complex.1
  refine ⟨E, hE, ?_, ?_⟩
  · intro c hc
    simp [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, complexMobiusPartsSample]
  · have hC : ∀ᶠ x : ℂ in 𝓝 0, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 0 by fun_prop) (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have hI : ContinuousAt (fun x : ℂ => (1 + x)⁻¹) 0 := by
      apply ContinuousAt.inv₀ (show ContinuousAt (fun x : ℂ => 1 + x) 0 by fun_prop)
      simp
    have hU : ∀ᶠ x : ℂ in 𝓝 0, (1 + x)⁻¹ ∈ Complex.slitPlane :=
      hI (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have hlog : Complex.log (2 : ℂ) ≠ 0 := by
      intro hh
      have hz := Complex.exp_log (show (2 : ℂ) ≠ 0 by norm_num)
      rw [hh, Complex.exp_zero] at hz
      norm_num at hz
    have hcont : ContinuousAt (fun x : ℂ => 2 * (1 + x)⁻¹) 0 := continuousAt_const.mul hI
    have hL : ∀ᶠ x : ℂ in 𝓝 0, Complex.log (2 * (1 + x)⁻¹) ≠ 0 := by
      have hh := (continuousAt_clog (by simp : 2 * (1 + (0 : ℂ))⁻¹ ∈ Complex.slitPlane)).comp
        (f := fun x : ℂ => 2 * (1 + x)⁻¹) hcont
      exact hh.eventually_ne (by simpa using hlog)
    have hH : ∀ᶠ x : ℂ in 𝓝 0, 1 + (1 + x)⁻¹ ≠ 0 :=
      (show ContinuousAt (fun x : ℂ => 1 + (1 + x)⁻¹) 0 from continuousAt_const.add hI).eventually_ne (by simp)
    filter_upwards [hC, hU, hL, hH] with x hc hu hl hh
    norm_num [rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReductionWithMovingArguments, rubi03_02_03Rule012LogOfLinearInLinearTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction, complexMobiusPartsSample, HasValueOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed,
      evalWithPowers, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PrincipalDomain.complex, Complex.cpow_one, Complex.cpow_neg_one, hc, hu, hl, hh, mul_ne_zero,
      Complex.slitPlane_ne_zero hc, intValue?_eq_some_iff]
    exact Or.inr ⟨-1, by norm_num⟩


end

end OSR.Rubi
