module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 6.7.7: `(f - f cosh(d + e x))^n` over `sinh(d/2 + e x/2)^(2 n)` is locally constant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings OSR.Rubi.Stated.Common Filter Topology

theorem Section06_07_07.hasNonzeroDerivativeNear_sinh (t a : ℂ) {b : ℂ} (hb : b ≠ 0) : HasNonzeroDerivativeNear t fun v => Complex.sinh (a + b * v) := by
  have h1 : ∀ v : ℂ, HasDerivAt (fun v => a + b * v) b v := fun v =>
    (((hasDerivAt_id' v).const_mul b).const_add a).congr_deriv (by simp)
  have ha : AnalyticAt ℂ (fun v => Complex.cosh (a + b * v)) t :=
    Complex.analyticAt_iff_eventually_differentiableAt.2
      (.of_forall fun v => (h1 v).ccosh.differentiableAt)
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have h2 := (h1 t).ccosh.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq h)
    have h3 := Complex.cosh_sq_sub_sinh_sq (a + b * t)
    rw [h.self_of_nhds, (mul_eq_zero.1 h2).resolve_right hb] at h3
    norm_num at h3
  · exact ⟨_, h.mono fun v hv => ⟨(h1 v).csinh, mul_ne_zero hv hb⟩⟩

theorem rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting.conditions rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting.body F'
      [((.app1 .sinh (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting.conditions F' rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting.result rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f, env "g" = g, env "n" = n at *
  obtain ⟨hg, hc⟩ := hc
  obtain rfl : g = -f := by linear_combination hg
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have E0 := L.fn.exp_ne (d * 2⁻¹ + e * x * 2⁻¹)
  have e2 : I.exp (d + e * x) = I.exp (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    rw [sq, ← L.fn.exp_add]
    congr 1
    ring
  have q := L.fn.hsq (d * 2⁻¹ + e * x * 2⁻¹)
  have c : I.fn .cosh (d + e * x) = 2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 + 1 := by
    rw [L.fn.cosh_exp, L.fn.sinh_exp, e2]
    generalize I.exp (d * 2⁻¹ + e * x * 2⁻¹) = E at *
    field_simp
    ring
  have s : I.fn .sinh (d + e * x) = 2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) *
      I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) := by
    rw [L.fn.sinh_exp, L.fn.sinh_exp, L.fn.cosh_exp, e2]
    generalize I.exp (d * 2⁻¹ + e * x * 2⁻¹) = E at *
    field_simp
    ring
  refine ⟨⟨hF1, L.sinh_defined _, hz⟩, ⟨⟨⟨hf, u0⟩, hF2⟩, ⟨L.sinh_defined _, w0⟩, hz⟩, ?_, ?_⟩
  · rw [c] at u0 ⊢
    rw [s]
    generalize I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) = C at *
    generalize I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) = S at *
    have f0 : f ≠ 0 := by
      rintro rfl
      exact u0 (by ring)
    rw [show f + -f * (2 * S ^ 2 + 1) = -2 * f * S ^ 2 by ring]
    field_simp
    ring
  · generalize P.pow (I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹)) (2 * n) = X1 at *
    field_simp

theorem rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting.conditions rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting] at hc'
  simp only [rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by
      slope_values [rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting]
      trivial, (Section06_07_07.hasNonzeroDerivativeNear_sinh t (env "d" * 2⁻¹)
      (mul_ne_zero hc'.2 (inv_ne_zero two_ne_zero))).congr fun v => by
        slope_values [rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting]
        exact congrArg Complex.sinh (by ring)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting.heads rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting.heads]) rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting]))

/-- `(sinh(d/2 + e x/2)^2)^n` in place of `sinh(d/2 + e x/2)^(2 n)`: it has a value for both signs of `sinh`. -/
def rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm : CalculusRule where
  id := "integration.rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.pow (.pow (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.int 2)) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.int 2)) (.var "n"))))]
  independent := ["F", "c", "a", "b", "f", "g", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.var "f") (.var "g")) (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := []
  priority := 206824
  description := "RUBI 6.7.7 #28"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:28" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#28"

noncomputable def rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm.heads : List HeadSemantics := []

theorem rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm.conditions rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm.body F'
      [((.pow (.app1 .sinh (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.int 2)),
        (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm.conditions F' rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm.result rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f, env "g" = g, env "n" = n at *
  obtain ⟨hg, hc⟩ := hc
  obtain rfl : g = -f := by linear_combination hg
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := pow_ne_zero_iff two_ne_zero |>.1 (L.pow.ne_zero _ _ hz)
  have h4 := L.alg.ne_zero _ _ hz
  have E0 := L.fn.exp_ne (d * 2⁻¹ + e * x * 2⁻¹)
  have e2 : I.exp (d + e * x) = I.exp (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    rw [sq, ← L.fn.exp_add]
    congr 1
    ring
  have q := L.fn.hsq (d * 2⁻¹ + e * x * 2⁻¹)
  have c : I.fn .cosh (d + e * x) = 2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 + 1 := by
    rw [L.fn.cosh_exp, L.fn.sinh_exp, e2]
    generalize I.exp (d * 2⁻¹ + e * x * 2⁻¹) = E at *
    field_simp
    ring
  have s : I.fn .sinh (d + e * x) = 2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) *
      I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) := by
    rw [L.fn.sinh_exp, L.fn.sinh_exp, L.fn.cosh_exp, e2]
    generalize I.exp (d * 2⁻¹ + e * x * 2⁻¹) = E at *
    field_simp
    ring
  refine ⟨⟨hF1, L.sinh_defined _, hz⟩, ⟨⟨⟨hf, u0⟩, hF2⟩, ⟨L.sinh_defined _, w0⟩, hz⟩, ?_, ?_⟩
  · rw [c] at u0 ⊢
    rw [s]
    generalize I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) = C at *
    generalize I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) = S at *
    have f0 : f ≠ 0 := by
      rintro rfl
      exact u0 (by ring)
    rw [show f + -f * (2 * S ^ 2 + 1) = -2 * f * S ^ 2 by ring]
    field_simp
    ring
  · generalize P.pow (I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) n = X1 at *
    field_simp

theorem rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm.heads rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm.heads], fun E _ => rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingAbsoluteValueForm] at hc hx ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f, env "g" = g, env "n" = n at *
  have u0 := L.pow.ne_zero _ _ hx.2.2
  refine .inl (sq_pos_of_ne_zero fun h => u0 ?_)
  have h1 : Real.sinh (d * 2⁻¹ + e * x * 2⁻¹) = 0 := h
  have h2 : d + e * x = 0 := by linear_combination 2 * Real.sinh_eq_zero.1 h1
  rw [h2]
  change f + g * Real.cosh 0 = 0
  rw [Real.cosh_zero]
  linear_combination hc.1

end OSR.Rubi
