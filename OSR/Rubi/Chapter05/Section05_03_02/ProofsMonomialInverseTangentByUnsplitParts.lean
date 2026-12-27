module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.ProofsRule019XPowerTimesLinearInArctanOfXPowerReduction
public import OSR.Rubi.Chapter05.Section05_03_02.ProofsRules020To024OfXPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ComplexArctanDerivative

@[expose] public section
noncomputable section

/-! # Monomial parts reductions without splitting nonintegral powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Keep the scaled monomial and the exponent power separate. -/
def rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers : CalculusRule := { rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate with
  id := "integration.rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:15"
  result := .app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))))) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))
    (.pow (.var "x") (.var "n"))) (.pow (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2))) (.int (-1))))]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers.conditions
      rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers.body rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers.result
      rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers.integrals := by
  intro env hcs t hF
  simp [rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers, rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hm : m + 1 ≠ 0 := by exact hcs
  have hx := K.ne_zero _ _ hbb.self_of_nhds
  have hdx := K.ne_zero _ _ hba.self_of_nhds
  have hd := left_ne_zero_of_mul hdx
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hkernel : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n) ^ 2 = 0 ∨
      P.powDefined (1 + (c * P.pow x n) ^ 2) (-1) := hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hk := K.ne_zero_of_ne_zero_or_powDefined_neg_one hkernel.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n)
    (atc.arctan _ hbc.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hdx _ _ 1 (by push_cast; ring)
  rw [hp]
  generalize P.pow t n = X at *
  generalize eM : m + 1 = M at *
  field_simp
  subst eM
  ring

theorem rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers_holds_real : rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers.HoldsForAllExponents .real :=
  rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers_holds_of_laws _ _ PowerDerivativeLaws.real ArctanDerivativeLaws.real

def rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers.heads : List HeadSemantics := []

theorem rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers_holds_complex : rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers.HoldsForAllExponentsWithHeads rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers.heads], fun E _ =>
    rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyWithUnsplitPowers_holds_of_laws _ _ (PowerDerivativeLaws.complexWithHeads E) (Toolkit.ArctanDerivativeLaws.complex_with_heads E)⟩

/-- Keep the scaled monomial and the exponent power separate. -/
def rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers : CalculusRule := { rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate with
  id := "integration.rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:16"
  result := .app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))
    (.pow (.var "x") (.var "n"))) (.pow (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2))) (.int (-1))))]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers.conditions
      rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers.body rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers.result
      rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers.integrals := by
  intro env hcs t hF
  simp [rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers, rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  have hm : m + 1 ≠ 0 := by exact hcs
  have hx := K.ne_zero _ _ hbb.self_of_nhds
  have hdx := K.ne_zero _ _ hba.self_of_nhds
  have hd := left_ne_zero_of_mul hdx
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hinv := hbc.self_of_nhds.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
  have hkernel : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n) ^ 2 = 0 ∨
      P.powDefined (1 + (c * P.pow x n) ^ 2) (-1) := by
    filter_upwards [hbc, hbd] with x hc hangle
    have hcx := hc.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
    have hne := atc.ne _ hangle
    left
    intro hz
    apply hne
    have key : 1 + (c * P.pow x n)⁻¹ ^ 2 = (1 + (c * P.pow x n) ^ 2) / (c * P.pow x n) ^ 2 := by
      generalize c * P.pow x n = Y at hcx ⊢
      field_simp
      ac_rfl
    rw [key, hz, zero_div]
  have hk := K.ne_zero_of_ne_zero_or_powDefined_neg_one hkernel.self_of_nhds
  have hi := atc.ne _ hbd.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_fun_comp (f := fun v => (c * P.pow v n)⁻¹)
    (atc.arctan _ hbd.self_of_nhds) (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_inv hinv)).const_mul _).const_add _)).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hdx _ _ 1 (by push_cast; ring)
  rw [hp]
  generalize P.pow t n = X at *
  generalize eM : m + 1 = M at *
  have hc := left_ne_zero_of_mul hinv
  have hX := right_ne_zero_of_mul hinv
  generalize I.arctan (c * X)⁻¹ = A at *
  have eq : (1 + (c * X)⁻¹ ^ 2)⁻¹ * (c * X)⁻¹ ^ 2 = (1 + (c * X) ^ 2)⁻¹ := by
    generalize c * X = Y at hinv hk hi ⊢
    field_simp
    rw [add_comm (Y ^ 2), div_self hk]
  have aux : (1 + (c * X)⁻¹ ^ 2)⁻¹ * ((c * X) ^ 2)⁻¹ = (1 + (c * X) ^ 2)⁻¹ := by
    simpa only [inv_pow] using eq
  simp only [← aux, ← inv_pow]
  generalize (1 + (c * X)⁻¹ ^ 2)⁻¹ = J at *
  field_simp
  subst eM
  ring

theorem rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers_holds_real : rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers.HoldsForAllExponents .real :=
  rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers_holds_of_laws _ _ PowerDerivativeLaws.real ArctanDerivativeLaws.real

def rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers.heads : List HeadSemantics := []

theorem rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers_holds_complex : rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers.HoldsForAllExponentsWithHeads rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers.heads], fun E _ =>
    rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionWithUnsplitPowers_holds_of_laws _ _ (PowerDerivativeLaws.complexWithHeads E) (Toolkit.ArctanDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
