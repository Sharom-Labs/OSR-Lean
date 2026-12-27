module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_03.ProofsRule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReduction

/-!
# Reductions with the conditions on the denominators only

Rubi 4.17.3.0 3.2.3 #9 test its parameters to decide when to use the formula.
The variants `DenominatorConditions` keep only what the result divides by and the equations between the coefficients: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Rubi 4.17.3.0 3.2.3 #9, with the conditions on its denominators only: only `h j - g k = 0` and `k n t (m + 1) ≠ 0` is left. -/
def rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions : CalculusRule := { rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate with
  id := rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 3.2.3 #9, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "h") (.var "j")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "k"))) (.int 0), .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions.conditions
      rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions.body rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions.result
      rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions, rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r, env "s" = s, env "t" = t_ at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨⟨hbd, hbe⟩, hbf⟩, hbg⟩, hbh⟩ := hF
  obtain ⟨he1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbh.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (s + t_ * I.ln (i * P.pow (g + h * x) n)) (m + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg, hbh] with x hba hbb hbc hbd hbe hbf hbg hbh
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero _ _ hbf
    have hbh0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbh
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg, hbh] with x hba hbb hbc hbd hbe hbf hbg hbh
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero _ _ hbf
    have hbh0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbh
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => s + t_ * I.ln (i * P.pow (g + h * v) n))
    hd1.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => i * P.pow (g + h * v) n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => g + h * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _)).fun_mul (hasDerivAt_fun_comp (f := fun v => e * P.pow (f * P.pow (a + b * v) p * P.pow (c + d * v) q) r)
    (lc.ln _ hbg.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => f * P.pow (a + b * v) p * P.pow
    (c + d * v) q) hbf.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => a + b * v)
    hbd.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hbe.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)))).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) (m + 1) = P.pow
    (s + t_ * I.ln (i * P.pow (g + h * t) n)) m * (s + t_ * I.ln (i * P.pow (g + h * t) n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbg hbh hd1 h1 h2 hp1
  generalize I.ln (e * P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r) = ln1 at *
  generalize P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r = W1 at *
  generalize P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) (m + 1) = W2 at *
  generalize P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) m = W3 at *
  generalize I.ln (i * P.pow (g + h * t) n) = ln2 at *
  generalize P.pow (g + h * t) n = W4 at *
  generalize P.pow (a + b * t) p = W5 at *
  generalize P.pow (c + d * t) q = W6 at *
  generalize hz1 : g + h * t = z1 at *
  generalize hz3 : s + t_ * ln2 = z3 at *
  generalize hz4 : a + b * t = z4 at *
  generalize hz5 : c + d * t = z5 at *
  have hbf_f : f ≠ 0 := by
    rintro rfl
    simp at hbf0
  have hbf_W5 : W5 ≠ 0 := by
    rintro rfl
    simp at hbf0
  have hbf_W6 : W6 ≠ 0 := by
    rintro rfl
    simp at hbf0
  generalize hz8 : j + k * t = z8 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3 hz4 hz5 hz8
  grind

theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions_holds_real : rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end OSR.Rubi
