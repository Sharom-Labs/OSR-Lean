module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules121To161WithLogarithmsAndGeneralForms
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules003To010AndUnreleasedRules150To151OfXPowerAndLinearPowerByParts
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules057To062ByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.CutThinQuadratic
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: a logarithm times a power of the arctangent, by parts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The derivative of `arctan(1/(c x))`, without a condition on `c`. -/
theorem Section05_03_04.hasDerivAt_arctan_mul_inv_expanded (A : ArctanDerivativeLaws I) {c t : 𝕜} (h0 : c * t ≠ 0) (h : I.arctanDefined (c * t)⁻¹) :
    1 + c ^ 2 * t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => I.arctan (c * v)⁻¹) (-c * (1 + c ^ 2 * t ^ 2)⁻¹) t := by
  have hw := (hasDerivAt_const_mul_id c t).fun_inv h0
  have h1 := A.ne _ h
  have c0 := left_ne_zero_of_mul h0
  have t0 := right_ne_zero_of_mul h0
  have e : 1 + c ^ 2 * t ^ 2 = (1 + (c * t)⁻¹ ^ 2) * (c * t) ^ 2 := by
    field_simp
    ring
  refine ⟨e ▸ mul_ne_zero h1 (pow_ne_zero 2 h0), ((A.arctan _ h).comp t hw).congr_deriv ?_⟩
  rw [e, mul_inv]
  field_simp

/-- The derivative of `arctan(c x)`. -/
theorem Section05_03_04.hasDerivAt_arctan_mul_expanded (A : ArctanDerivativeLaws I) {c t : 𝕜} (h : I.arctanDefined (c * t)) :
    1 + c ^ 2 * t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => I.arctan (c * v)) (c * (1 + c ^ 2 * t ^ 2)⁻¹) t := by
  have h1 := A.ne _ h
  rw [mul_pow] at h1
  refine ⟨h1, ((A.arctan _ h).comp t (hasDerivAt_const_mul_id c t)).congr_deriv ?_⟩
  rw [mul_pow]
  ring

/-- The derivatives of `ln (f + g x)` and `ln (f + g x²)`. -/
theorem Section05_03_04.hasDerivAt_ln_linear (lc : LogDerivativeLaws I) {f g t : 𝕜} (h : I.lnDefined (f + g * t)) :
    f + g * t ≠ 0 ∧ HasDerivAt (fun v => I.ln (f + g * v)) (g * (f + g * t)⁻¹) t :=
  ⟨lc.ln_ne _ h, ((lc.ln _ h).comp t ((hasDerivAt_const_mul_id g t).const_add f)).congr_deriv (by ring)⟩

theorem Section05_03_04.hasDerivAt_ln_quadratic (lc : LogDerivativeLaws I) {f g t : 𝕜} (h : I.lnDefined (f + g * t ^ 2)) :
    f + g * t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => f + g * v ^ 2) (2 * g * t) t ∧
      HasDerivAt (fun v => I.ln (f + g * v ^ 2)) (2 * g * t * (f + g * t ^ 2)⁻¹) t := by
  have h1 : HasDerivAt (fun v => f + g * v ^ 2) (2 * g * t) t :=
    (((hasDerivAt_pow 2 t).const_mul g).const_add f).congr_deriv (by push_cast; ring)
  exact ⟨lc.ln_ne _ h, h1, ((lc.ln _ h).comp t h1).congr_deriv (by ring)⟩

/-- `RUBI`'s rule with the other sign: the derivative of `arccot(c x)` is `-c/(1 + c² x²)`. -/
def rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected : CalculusRule := {rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReduction with
  id := rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReduction.id ++ "Corrected"
  result := (.app2 .add (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))}

/-- The heads that rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected may use. -/
def rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected.heads : List HeadSemantics := []

theorem rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction_holds_of_laws (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction.conditions rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction.body rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction.result rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, p1, b0, c0, -⟩ := hc
  have hA : I.arctanDefined ((env "c" * t)) := by tauto
  have hP : P.powDefined (env "a" + env "b" * I.arctan ((env "c" * t))) (env "p") := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t) := by tauto
  have h1 : env "d" + env "e" * t ^ 2 ≠ 0 := by tauto
  have hw := Section05_03_04.hasDerivAt_const_mul_id (env "c") t
  have g4 := (Section05_03_04.hasDerivAt_arctan_mul_expanded A hA).1
  have e1 : (1 + (env "c" * t) ^ 2)⁻¹ * env "c" = env "c" * (1 + env "c" ^ 2 * t ^ 2)⁻¹ := by
    rw [mul_pow]
    ring
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (eU ▸ h1)
  obtain ⟨g1, -, g3⟩ := Section05_03_04.hasDerivAt_add_mul_arctan_pow_add_one L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨l1, l2⟩ := Section05_03_04.hasDerivAt_ln_linear lc hl
  rw [e1] at g3
  have k0 : env "b" * env "c" * env "d" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) p1
  refine ⟨_, fun _ => -1 * env "g" * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring, ((g3.fun_mul l2).const_mul ((env "b" * env "c" * env "d" * (env "p" + 1))⁻¹)),
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.arctan ((env "c" * t))) (env "p") = V
  generalize P.pow (env "a" + env "b" * I.arctan ((env "c" * t))) (env "p" + 1) = V'
  rw [eU]
  field_simp
  ring

theorem rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_of_laws (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy.conditions rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy.body rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy.result rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, p1, b0, c0, -⟩ := hc
  have hA : I.arctanDefined ((env "c" * t)) := by tauto
  have hP : P.powDefined (env "a" + env "b" * I.arctan ((env "c" * t))) (env "p") := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t) := by tauto
  have h1 : env "d" + env "e" * t ^ 2 ≠ 0 := by tauto
  have hw := Section05_03_04.hasDerivAt_const_mul_id (env "c") t
  have g4 := (Section05_03_04.hasDerivAt_arctan_mul_expanded A hA).1
  have e1 : (1 + (env "c" * t) ^ 2)⁻¹ * env "c" = env "c" * (1 + env "c" ^ 2 * t ^ 2)⁻¹ := by
    rw [mul_pow]
    ring
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (eU ▸ h1)
  obtain ⟨g1, -, g3⟩ := Section05_03_04.hasDerivAt_add_mul_arctan_pow_add_one L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨l1, l2⟩ := Section05_03_04.hasDerivAt_ln_linear lc hl
  rw [e1] at g3
  have k0 : env "b" * env "c" * env "d" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) p1
  refine ⟨_, fun _ => -1 * env "g" * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring, ((g3.fun_mul l2).const_mul ((env "b" * env "c" * env "d" * (env "p" + 1))⁻¹)),
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.arctan ((env "c" * t))) (env "p") = V
  generalize P.pow (env "a" + env "b" * I.arctan ((env "c" * t))) (env "p" + 1) = V'
  rw [eU]
  field_simp
  ring

theorem rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected_holds_of_laws (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected.conditions rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected.body rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected.result rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected, rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, p1, b0, -⟩ := hc
  have hA : I.arctanDefined ((env "c" * t)⁻¹) := by tauto
  have hP : P.powDefined (env "a" + env "b" * I.arctan ((env "c" * t)⁻¹)) (env "p") := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t) := by tauto
  have h1 : env "d" + env "e" * t ^ 2 ≠ 0 := by tauto
  have q0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have hw := (Section05_03_04.hasDerivAt_const_mul_id (env "c") t).fun_inv q0
  have g4 := (Section05_03_04.hasDerivAt_arctan_mul_inv_expanded A q0 hA).1
  have e1 : (1 + (env "c" * t)⁻¹ ^ 2)⁻¹ * (-env "c" / (env "c" * t) ^ 2) = -env "c" * (1 + env "c" ^ 2 * t ^ 2)⁻¹ :=
    ((A.arctan _ hA).comp t hw).unique (Section05_03_04.hasDerivAt_arctan_mul_inv_expanded A q0 hA).2
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (eU ▸ h1)
  obtain ⟨g1, -, g3⟩ := Section05_03_04.hasDerivAt_add_mul_arctan_pow_add_one L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨l1, l2⟩ := Section05_03_04.hasDerivAt_ln_linear lc hl
  rw [e1] at g3
  have k0 : env "b" * env "c" * env "d" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) p1
  refine ⟨_, fun _ => env "g" * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring, ((g3.fun_mul l2).const_mul (-1 * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹)),
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.arctan ((env "c" * t)⁻¹)) (env "p") = V
  generalize P.pow (env "a" + env "b" * I.arctan ((env "c" * t)⁻¹)) (env "p" + 1) = V'
  rw [eU]
  field_simp
  ring

/-- `x^m`, `x^(m + 1)`, and `x^(m + 2)`. -/
theorem Section05_03_04.pow_add_one_and_pow_add_two (L : InterpretationLaws I P) {t m : 𝕜} (hx : P.powDefined t m) :
    P.powDefined t (m + 1) ∧ P.powDefined t (m + 2) ∧ P.pow t (m + 1) = P.pow t m * t ∧
      P.pow t (m + 2) = P.pow t m * t ^ 2 ∧ HasDerivAt (fun v => P.pow v (m + 1)) ((m + 1) * P.pow t m) t := by
  have h1 : P.powDefined t (m + 1) := L.powDefined_add_one_iff.2 hx
  have h2 : P.powDefined t (m + 2) := by
    have := L.powDefined_add_one_iff.2 h1
    rwa [show m + 1 + 1 = m + 2 by ring] at this
  have t0 : t ≠ 0 := L.pow.ne_zero _ _ hx
  refine ⟨h1, h2, L.pow_add_one t0, ?_, ?_⟩
  · rw [show m + 2 = m + 1 + 1 by ring, L.pow_add_one t0, L.pow_add_one t0]
    ring
  · exact (L.hasDerivAt_pow_comp (p := m + 1) (hasDerivAt_id' t) (.inr h1)).congr_deriv (by
      rw [show m + 1 + -1 = m by ring, mul_one])

theorem rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.conditions rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.body rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.result rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  have hA : I.arctanDefined ((env "c" * t)) := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨g4, hθ⟩ := Section05_03_04.hasDerivAt_arctan_mul_expanded A hA
  obtain ⟨l1, l2, l3⟩ := Section05_03_04.hasDerivAt_ln_quadratic lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g", fun _ => -1 * env "b" * env "c", _, fun v z₁ z₂ => by ring,
    ((hasDerivAt_id' t).fun_mul t2).fun_mul t1, hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  field_simp
  ring

theorem rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.conditions rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.body rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.result rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  have hA : I.arctanDefined ((env "c" * t)⁻¹) := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  have q0 : env "c" * t ≠ 0 := by tauto
  obtain ⟨g4, hθ⟩ := Section05_03_04.hasDerivAt_arctan_mul_inv_expanded A q0 hA
  obtain ⟨l1, l2, l3⟩ := Section05_03_04.hasDerivAt_ln_quadratic lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g", fun _ => env "b" * env "c", _, fun v z₁ z₂ => by ring,
    ((hasDerivAt_id' t).fun_mul t2).fun_mul t1, hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  field_simp
  ring

theorem rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.conditions rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.body rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.result rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  have hA : I.arctanDefined ((env "c" * t)) := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨g4, hθ⟩ := Section05_03_04.hasDerivAt_arctan_mul_expanded A hA
  obtain ⟨l1, l2, l3⟩ := Section05_03_04.hasDerivAt_ln_quadratic lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨m1, -⟩ := hc
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3, x4, x5⟩ := Section05_03_04.pow_add_one_and_pow_add_two L hx
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹, fun _ => -1 * env "b" * env "c" * (env "m" + 1)⁻¹, _, fun v z₁ z₂ => by ring,
    ((x5.fun_mul t2).fun_mul t1).mul_const (env "m" + 1)⁻¹, hasDerivAt_const _ _, hasDerivAt_const _ _,
    by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [x3, x4]
  generalize P.pow t (env "m") = X
  field_simp
  ring

theorem rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.conditions rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.body rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.result rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  have hA : I.arctanDefined ((env "c" * t)⁻¹) := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  have q0 : env "c" * t ≠ 0 := by tauto
  obtain ⟨g4, hθ⟩ := Section05_03_04.hasDerivAt_arctan_mul_inv_expanded A q0 hA
  obtain ⟨l1, l2, l3⟩ := Section05_03_04.hasDerivAt_ln_quadratic lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨m1, -⟩ := hc
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3, x4, x5⟩ := Section05_03_04.pow_add_one_and_pow_add_two L hx
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹, fun _ => env "b" * env "c" * (env "m" + 1)⁻¹, _, fun v z₁ z₂ => by ring,
    ((x5.fun_mul t2).fun_mul t1).mul_const (env "m" + 1)⁻¹, hasDerivAt_const _ _, hasDerivAt_const _ _,
    by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [x3, x4]
  generalize P.pow t (env "m") = X
  field_simp
  ring

theorem rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction.conditions rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction.body rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction.result rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  have hA : I.arctanDefined ((env "c" * t)⁻¹) := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  have q0 : env "c" * t ≠ 0 := by tauto
  obtain ⟨g4, hθ⟩ := Section05_03_04.hasDerivAt_arctan_mul_inv_expanded A q0 hA
  obtain ⟨l1, l2, l3⟩ := Section05_03_04.hasDerivAt_ln_quadratic lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨hg, g0⟩ := hc
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have f0 : env "f" ≠ 0 := right_ne_zero_of_mul (hg ▸ g0)
  have k0 : ¬2 * env "g" = 0 := mul_ne_zero two_ne_zero g0
  refine ⟨_, fun _ => env "b" * (env "c")⁻¹, fun _ => -1 * (env "b" * env "c" * env "e"), _, fun v z₁ z₂ => by ring,
    (((l2.fun_mul t2).fun_mul (t1.fun_pow 2)).mul_const (2 * env "g")⁻¹).fun_add
      ((((hasDerivAt_pow 2 t).const_mul (-1 * env "e")).fun_mul (t1.fun_pow 2)).mul_const (2 : 𝕜)⁻¹),
    hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  have eU : env "f" + env "g" * t ^ 2 = env "f" * (1 + env "c" ^ 2 * t ^ 2) := by rw [hg]; ring
  rw [eU] at l1 ⊢
  rw [hg]
  push_cast
  field_simp
  ring

theorem rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction.heads rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction.heads], fun E _ => rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction.heads rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_cons (fun env _ => Section05_03_04.branchCutsAreThin_arctan _ env (by simp)) fun env hc t hF =>
      frequently_linear_off_branch_cut (by decide) (by
        have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
        simp only [rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction] at hc
        read_rule at hc
        exact hc.2.2.2.2) hF)
    fun E _ => rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy.heads rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy.heads], fun E _ => rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy.heads rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy.heads])
    (fun E _ => branchCutsAreThin_cons (fun env _ => Section05_03_04.branchCutsAreThin_arctan _ env (by simp)) fun env hc t hF =>
      frequently_linear_off_branch_cut (by decide) (by
        have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
        simp only [rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy] at hc
        read_rule at hc
        exact hc.2.2.2.2) hF)
    fun E _ => rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected.heads rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected.heads], fun E _ => rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected.heads rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected.heads])
    (fun E _ => branchCutsAreThin_cons (fun env _ => Section05_03_04.branchCutsAreThin_arccot (by decide) env (by simp)) fun env hc t hF =>
      frequently_linear_off_branch_cut (by decide) (by
        have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
        simp only [rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected, rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReduction] at hc
        read_rule at hc
        exact hc.2.2.2) hF)
    fun E _ => rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.heads rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.heads], fun E _ => rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.heads rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.heads])
    (fun E _ => branchCutsAreThin_cons (fun env _ => Section05_03_04.branchCutsAreThin_arctan _ env (by simp)) fun env hc t hF =>
      frequently_quadratic_off_branch_cut (by decide) (by
        have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
        simp only [rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction] at hc
        read_rule at hc
        exact hc) hF)
    fun E _ => rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.heads rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.heads], fun E _ => rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.heads rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.heads])
    (fun E _ => branchCutsAreThin_cons (fun env _ => Section05_03_04.branchCutsAreThin_arccot (by decide) env (by simp)) fun env hc t hF =>
      frequently_quadratic_off_branch_cut (by decide) (by
        have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
        simp only [rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction] at hc
        read_rule at hc
        exact hc) hF)
    fun E _ => rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.heads rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.heads], fun E _ => rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.heads rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction.heads])
    (fun E _ => branchCutsAreThin_cons (fun env _ => Section05_03_04.branchCutsAreThin_arctan _ env (by simp)) fun env hc t hF =>
      frequently_quadratic_off_branch_cut (by decide) (by
        have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
        simp only [rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction] at hc
        read_rule at hc
        exact hc.2) hF)
    fun E _ => rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.heads rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.heads], fun E _ => rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.heads rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction.heads])
    (fun E _ => branchCutsAreThin_cons (fun env _ => Section05_03_04.branchCutsAreThin_arccot (by decide) env (by simp)) fun env hc t hF =>
      frequently_quadratic_off_branch_cut (by decide) (by
        have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
        simp only [rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction] at hc
        read_rule at hc
        exact hc.2) hF)
    fun E _ => rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction.heads rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction.heads], fun E _ => rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction.heads rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction.heads])
    (fun E _ => branchCutsAreThin_cons (fun env _ => Section05_03_04.branchCutsAreThin_arccot (by decide) env (by simp)) fun env hc t hF =>
      frequently_quadratic_off_branch_cut (by decide) (by
        have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
        simp only [rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction] at hc
        read_rule at hc
        exact .inl hc.2) hF)
    fun E _ => rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
