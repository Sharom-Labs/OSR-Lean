module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #19: keep only conditions used by the written formula. -/
def rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion with
    id := "integration.rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansionWithWrittenDivisors"
    conditions := [] }

theorem rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansionWithWrittenDivisors.conditions
      rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansionWithWrittenDivisors.body rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansionWithWrittenDivisors.result
      rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansionWithWrittenDivisors.integrals := by
  intro env _ t hF
  simp [rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansionWithWrittenDivisors, rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hba0 := fc.tan_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.tan_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : b ≠ 0 := fun h => hbb0 (by simp [h])
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (m + 1) = P.pow (b * I.tan (e + f * t)) m *
    (b * I.tan (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (m + 1) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_b : b ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  field_simp


theorem rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansionWithWrittenDivisors_holds_real : rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansionWithWrittenDivisors_holds_complex : rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- #55: keep only conditions used by the written formula. -/
def rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansion with
    id := "integration.rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansionWithWrittenDivisors"
    conditions := [.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)] }

theorem rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansionWithWrittenDivisors.conditions
      rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansionWithWrittenDivisors.body rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansionWithWrittenDivisors.result
      rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansionWithWrittenDivisors, rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have hn3 := hcs
  have hba0 := fc.tan_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.tan_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  simp only [fc.tan_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) m = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * (sn1 * cs1⁻¹) = z2 at *
  generalize hz4 : c + d * (sn1 * cs1⁻¹) = z4 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  field_simp
  subst hw3 hz2 hz4
  grind


theorem rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansionWithWrittenDivisors_holds_real : rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansionWithWrittenDivisors_holds_complex : rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- #57: keep only conditions used by the written formula. -/
def rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewritingWithWrittenDivisors : CalculusRule :=
  { rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewriting with
    id := "integration.rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewritingWithWrittenDivisors"
    conditions := [.int (.var "m")] }

theorem rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewritingWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewritingWithWrittenDivisors.conditions
      rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewritingWithWrittenDivisors.body rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewritingWithWrittenDivisors.result
      rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewritingWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewritingWithWrittenDivisors, rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨M0, hi_m⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.tan_ne _ h
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h4] with x h
    intro h0
    exact K.ne_zero_of_ne_zero_or_powDefined_neg_one h (by rw [fc.tan_eq, h0]; simp)
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.fn .cot (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.cot_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 →
      b + a * I.fn .cot (e + f * x) = (a + b * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 →
      d * I.fn .cot (e + f * x) = d * (I.tan (e + f * x))⁻¹ := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h5.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h5] with x s0 c0 h2x h5x
      first
        | exact fc.cot_of _ s0
        | (rw [e2 x s0 c0]; exact K.defined_of_eq_add_int ((-M0)) h5x (by push_cast; ring))
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x s0 c0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0 c0]
  rw [e2 t s0 c0]
  rw [K.pow_eq_pow_mul_zpow ((-M0)) h5t (show n + (-(↑M0 : 𝕜)) = n + (((-M0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (d * (I.tan (e + f * t))⁻¹) n = W at *
  generalize a + b * I.tan (e + f * t) = B1 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg]
  field_simp


theorem rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewritingWithWrittenDivisors_holds_real : rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewritingWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewritingWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewritingWithWrittenDivisors_holds_complex : rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewritingWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewritingWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- #58: keep only conditions used by the written formula. -/
def rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewritingWithWrittenDivisors : CalculusRule :=
  { rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewriting with
    id := "integration.rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewritingWithWrittenDivisors"
    conditions := [.int (.var "m")] }

theorem rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewritingWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewritingWithWrittenDivisors.conditions
      rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewritingWithWrittenDivisors.body rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewritingWithWrittenDivisors.result
      rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewritingWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewritingWithWrittenDivisors, rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨M0, hi_m⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.cot_ne _ h
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h4] with x h
    intro h0
    exact K.ne_zero_of_ne_zero_or_powDefined_neg_one h (by rw [fc.cot_eq, h0]; simp)
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.tan (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.tan_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 →
      b + a * I.tan (e + f * x) = (a + b * I.fn .cot (e + f * x)) * I.tan (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 →
      d * I.tan (e + f * x) = d * (I.fn .cot (e + f * x))⁻¹ := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h5.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h5] with x s0 c0 h2x h5x
      first
        | exact fc.tan_of _ c0
        | (rw [e2 x s0 c0]; exact K.defined_of_eq_add_int ((-M0)) h5x (by push_cast; ring))
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x s0 c0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0 c0]
  rw [e2 t s0 c0]
  rw [K.pow_eq_pow_mul_zpow ((-M0)) h5t (show n + (-(↑M0 : 𝕜)) = n + (((-M0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (d * (I.fn .cot (e + f * t))⁻¹) n = W at *
  generalize a + b * I.fn .cot (e + f * t) = B1 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg]
  field_simp


theorem rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewritingWithWrittenDivisors_holds_real : rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewritingWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewritingWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewritingWithWrittenDivisors_holds_complex : rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewritingWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewritingWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


end OSR.Rubi
