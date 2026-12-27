module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules121To161WithLogarithmsAndGeneralForms
public import OSR.Toolkit.ArctanSum
public import OSR.Toolkit.CutResultLaws
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules019To020InClosedForm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LogAbs
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: `1/((d + e x²) (a + b arccot(c x)) (a + b arctan(c x)))` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

/-- `2 a + b (arccot(c x) + arctan(c x))` is not 0. -/
theorem Section05_03_04.two_mul_add_arccot_add_arctan_ne_zero [CharZero 𝕜] (T : ArctanAddArctanInvLaw I) {a b z : 𝕜} (z0 : z ≠ 0) (h1 : I.arctanDefined z)
    (h2 : I.arctanDefined z⁻¹) (h3 : ¬4 * a + b * I.pi = 0) (h4 : ¬4 * a + -1 * b * I.pi = 0) :
    2 * a + b * I.arctan z⁻¹ + b * I.arctan z ≠ 0 := by
  intro h
  rcases T z z0 h1 h2 with hs | hs
  · exact h3 (by linear_combination 2 * h - b * hs)
  · exact h4 (by linear_combination 2 * h - b * hs)

/-- The derivative of the result, at a point where the integrand has a value. -/
theorem Section05_03_04.hasDerivAt_log_linear_arccot_arctan_quotient [CharZero 𝕜] (A : ArctanDerivativeLaws I) {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : IsLogarithmOn g S)
    {a b c d e t : 𝕜} (he : e = c ^ 2 * d) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (t0 : c * t ≠ 0)
    (h1 : I.arctanDefined (c * t)) (h2 : I.arctanDefined (c * t)⁻¹)
    (s1 : S (a + b * I.arctan (c * t)⁻¹)) (s2 : S (a + b * I.arctan (c * t)))
    (hs : 2 * a + b * I.arctan (c * t)⁻¹ + b * I.arctan (c * t) ≠ 0) :
    HasDerivAt (fun v => (-1 * g (a + b * I.arctan (c * v)⁻¹) + g (a + b * I.arctan (c * v))) *
        (b * c * d * (2 * a + b * I.arctan (c * v)⁻¹ + b * I.arctan (c * v)))⁻¹)
      ((d + e * t ^ 2) * (a + b * I.arctan (c * t)⁻¹) * (a + b * I.arctan (c * t)))⁻¹ t := by
  have dI := hasDerivAt_arctan_mul_inv A t0 h2
  have dA := hasDerivAt_arctan_mul A h1
  have y1 := G.ne _ s1
  have y2 := G.ne _ s2
  have hS : HasDerivAt (fun v => 2 * a + b * I.arctan (c * v)⁻¹ + b * I.arctan (c * v)) 0 t :=
    (((dI.2.const_mul b).const_add (2 * a)).fun_add (dA.const_mul b)).congr_deriv (by ring)
  have hd := (hS.const_mul (b * c * d)).fun_inv (mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) hs)
  have hn := ((G.comp ((dI.2.const_mul b).const_add a) s1).const_mul (-1)).fun_add
    (G.comp ((dA.const_mul b).const_add a) s2)
  refine (hn.fun_mul hd).congr_deriv ?_
  have u0 := dI.1
  rw [he, show d + c ^ 2 * d * t ^ 2 = d * (1 + (c * t) ^ 2) by ring]
  clear hn hd hS dI dA
  generalize I.arctan (c * t)⁻¹ = p at *
  generalize I.arctan (c * t) = q at *
  generalize 1 + (c * t) ^ 2 = u at *
  rw [show 2 * a + b * p + b * q = (a + b * p) + (a + b * q) by ring] at hs ⊢
  generalize a + b * p = y at *
  generalize a + b * q = z at *
  field_simp
  ring

end

/-- `ln|u|` for `ln(u)`. -/
def rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormRealForm : CalculusRule := {rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm with
  id := rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm.id ++ "RealForm"
  result := .app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.app1 .ln (.app1 .abs (.app2 .add (.var "a")
      (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))))
      (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))))
    (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d"))
      (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.var "b")
        (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))
        (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.int (-1)))}

/-- The heads `rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormRealForm` uses. -/
def rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormRealForm.heads : List HeadSemantics := []

theorem rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormRealForm.heads rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedFormRealForm, rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0, k1, k2⟩ := hc
  have A := ArctanDerivativeLaws.real_with_heads E
  have G := IsLogarithmOn.real_ln_abs E
  obtain ⟨⟨⟨t0, h2⟩, h1⟩, hy⟩ := hF.self_of_nhds
  obtain ⟨-, d0, y1⟩ := Section05_03_04.quadratic_mul_factors_ne_zero he (left_ne_zero_of_mul hy)
  refine ⟨_, _, Section05_03_04.hasDerivAt_log_linear_arccot_arctan_quotient A G he b0 c0 d0 t0 h1 h2 y1 (right_ne_zero_of_mul hy)
    (Section05_03_04.two_mul_add_arccot_add_arctan_ne_zero (.realWithHeads E) t0 h1 h2 k1 k2), by ring, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  obtain ⟨⟨⟨v0, h2⟩, h1⟩, hy⟩ := hv
  exact ⟨⟨⟨⟨⟨v0, h2⟩, abs_defined_real _ _⟩, (ln_defined_abs_real _ _).2 (Section05_03_04.quadratic_mul_factors_ne_zero he (left_ne_zero_of_mul hy)).2.2⟩,
    ⟨h1, abs_defined_real _ _⟩, (ln_defined_abs_real _ _).2 (right_ne_zero_of_mul hy)⟩, ⟨⟨v0, h2⟩, h1⟩,
    mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) (Section05_03_04.two_mul_add_arccot_add_arctan_ne_zero (.realWithHeads E) v0 h1 h2 k1 k2)⟩

theorem rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm.conditions rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm.body rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm.offCutComplex :=
  branchCutsAreThin_cons_of_deriv (branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_moves (by decide)) fun env hc t hF => by
    simp only [rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨he, b0, c0, _⟩ := hc
    have A := ArctanDerivativeLaws.complex_away_from_log_cut E
    refine ⟨fun v => env "b" * (-env "c" * (1 + (env "c" * v) ^ 2)⁻¹), hF.mono fun v hv => ⟨hv.1.1.1,
      ((Section05_03_04.hasDerivAt_arctan_mul_inv A hv.1.1.1.1 hv.2.2).2.const_mul (env "b")).const_add (env "a"), ?_⟩⟩
    exact mul_ne_zero b0 (mul_ne_zero (neg_ne_zero.2 c0) (inv_ne_zero (Complex.slitPlane_ne_zero hv.2.1)))) fun env hc t hF => by
    simp only [rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨he, b0, c0, _⟩ := hc
    have A := ArctanDerivativeLaws.complex_away_from_log_cut E
    refine ⟨fun v => env "b" * (env "c" * (1 + (env "c" * v) ^ 2)⁻¹), hF.mono fun v hv => ⟨hv.1.1.2,
      ((Section05_03_04.hasDerivAt_arctan_mul A hv.2.2.1).const_mul (env "b")).const_add (env "a"), ?_⟩⟩
    exact mul_ne_zero b0 (mul_ne_zero c0 (inv_ne_zero (Complex.slitPlane_ne_zero hv.2.2.1)))

/-- Off the branch cuts of the arctangents and of the logarithms in the result. -/
theorem rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm.heads rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm.heads]) (fun E _ => rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm_branch_cuts_thin_complex E)
    fun E _ env hc t hF => ?_
  simp only [rubi05_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccotAndLinearInArctanClosedForm, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0, k1, k2⟩ := hc
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨⟨⟨⟨t0, h2⟩, h1⟩, hy⟩, s2, s1, -⟩ := hF.self_of_nhds
  obtain ⟨-, d0, -⟩ := Section05_03_04.quadratic_mul_factors_ne_zero he (left_ne_zero_of_mul hy)
  refine ⟨_, _, Section05_03_04.hasDerivAt_log_linear_arccot_arctan_quotient A (IsLogarithmOn.complex_away_from_log_cut E) he b0 c0 d0 t0 h1 h2 s1 s2
    (Section05_03_04.two_mul_add_arccot_add_arctan_ne_zero (.complex_away_from_log_cut E) t0 h1 h2 k1 k2), by ring, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  obtain ⟨⟨⟨⟨v0, h2⟩, h1⟩, hy⟩, s2, s1, -⟩ := hv
  exact ⟨⟨⟨⟨v0, h2⟩, s1⟩, h1, s2⟩, ⟨⟨v0, h2⟩, h1⟩,
    mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) (Section05_03_04.two_mul_add_arccot_add_arctan_ne_zero (.complex_away_from_log_cut E) v0 h1 h2 k1 k2)⟩

end OSR.Rubi
