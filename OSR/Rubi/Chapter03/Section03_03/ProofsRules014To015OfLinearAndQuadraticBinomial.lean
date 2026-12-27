module

public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
import Mathlib.Data.String.Basic
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "g") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "e", "f", "g"]
  conditions := [.eq (.var "c") (.app2 .mul (.int 2) (.var "d")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.var "f")) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "g"))) (.int 0),
    .ne (.var "g") (.int 0)]
  priority := 19324
  description := "RUBI 3.3 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:14" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#14"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents {K : Type} [NontriviallyNormedField K] [CharZero K]
    (I : FieldInterpretation K) (op : IsOpen {z | I.lnDefined z}) :
    SubstitutionHolds I "x" rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.conditions rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.body rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.result
      rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.integrals rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.substs := by
  apply substitution_holds_with_constant_factor rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.body (rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:K) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.conditions[0]! ∈ rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate])
  have g1 := hc _ (show rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.conditions[1]! ∈ rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate])
  have g2 := hc _ (show rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.conditions[2]! ∈ rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate])
  rnorm [rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate, Condition.Holds,Defined,eval,im,i2] at g0 g1 g2
  have ht := hF.self_of_nhds
  rnorm [rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,im,i2] at hF ht ⊢
  let U := env "d"+env "e"*t
  have hu : U≠0 := by tauto
  let Q := env "f"+env "g"*t^2
  have hq : Q≠0 := by tauto
  have he : env "e"≠0 := by
    intro hz
    have d0 : env "d"=0 := by simpa [hz,g2] using g1
    apply hu; simp [U,hz,d0]
  have den : (1+ -(2*env "d"*U⁻¹))*U^2*env "g"=env "e"^2*Q := by
    field_simp [hu]
    dsimp [U,Q]
    grobner
  have nz : 1+ -(2*env "d"*U⁻¹) ≠ 0 := by intro hz; rw [hz] at den; simp [he,hq] at den
  have near : ∀ᶠ w in 𝓝 (U⁻¹), 1+ -(2*env "d"*w)≠0 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id).neg).eventually_ne nz
  have hlog : I.lnDefined (2*env "d"*U⁻¹) := by rw [←g0]; tauto
  have nearLog : ∀ᶠ w in 𝓝 (U⁻¹), I.lnDefined (2*env "d"*w) :=
    (continuousAt_const.mul continuousAt_id).tendsto (op.mem_nhds hlog)
  have dU := (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")).inv hu
  refine ⟨g2, hF.1.1, ⟨nearLog,near⟩, _, dU, ?_⟩
  rw [g0]
  change I.ln (2*env "d"*U⁻¹)*Q⁻¹ = -(env "e"*(env "g")⁻¹*(I.ln (2*env "d"*U⁻¹)*(1+ -(2*env "d"*U⁻¹))⁻¹)*(-(env "e"*1)/U^2))
  generalize I.ln (2*env "d"*U⁻¹) = L
  generalize 1+ -(2*env "d"*U⁻¹) = B at den nz ⊢
  field_simp [hu,hq,nz,g2]
  linear_combination L*den

theorem rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.Holds .real := rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real isOpen_Ioi

theorem rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate_holds_complex_integer_exponents : rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.Holds .complex := rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex isOpen_ne

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.3 #15**, in an interpretation whose logarithm adds when the first
factor is positive. -/
theorem rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hpos : ∀ p : 𝕜, I.lt 0 p → p ≠ 0 ∧ I.lnDefined p)
    (hsplit : ∀ p q : 𝕜, I.lt 0 p → I.lnDefined (p * q) →
      I.lnDefined q ∧ I.ln (p * q) = I.ln p + I.ln q) :
    ReductionHolds I "x" rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.conditions rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.body rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.result
      rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1))))
    (.int 0)) (by simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion])
  obtain ⟨hpd, -, hlt⟩ := hgt
  simp [Defined, eval, Toolkit.toInt_neg_one] at hpd hlt
  have hd : env "d" ≠ 0 := hpd.2
  have hP := hpos _ hlt
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.body →
      env "d" + env "e" * w ≠ 0 ∧ I.lnDefined (env "c" * (env "d" + env "e" * w)⁻¹) ∧
        env "f" + env "g" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have h2 : (2 : 𝕜) ≠ 0 := hpd.1
  have key : ∀ w, env "d" + env "e" * w ≠ 0 → env "c" * (env "d" + env "e" * w)⁻¹ =
      env "c" * ((env "d")⁻¹ * 2⁻¹) * (2 * env "d" * (env "d" + env "e" * w)⁻¹) := by
    intro w hw
    field_simp
    try ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    have hq := (hsplit _ _ hlt (by rw [← key w h1]; exact h2)).1
    rcases hi with rfl | rfl <;> simp [Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, h1, h3, hd]
    exact hq
  · exact Eventually.of_forall fun _ => by
      simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd, hP.2]
      exact h2
  · simp only [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.integrals.map (·.1)) Φ "x" w)
        rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.result) = fun w =>
          (env "a" + env "b" * I.ln (env "c" * ((env "d")⁻¹ * 2⁻¹))) * Φ "I1" w +
            env "b" * Φ "I2" w := by
      funext w
      simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    obtain ⟨h1, h2, h3⟩ := hD t hF.self_of_nhds
    have hs := hsplit _ _ hlt (by rw [← key t h1]; exact h2)
    simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [key t h1, hs.2]
    ring

theorem rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion_holds_real_integer_exponents : rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.Holds .real := by
  refine rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.real (fun p hp => ?_) (fun p q hp hpq => ?_)
  · simp only [FieldInterpretation.real] at hp ⊢
    exact ⟨hp.ne', hp⟩
  · simp only [FieldInterpretation.real] at hp hpq ⊢
    have hq : 0 < q := pos_of_mul_pos_right hpq hp.le
    exact ⟨hq, Real.log_mul hp.ne' hq.ne'⟩

theorem rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.Holds .complex := by
  refine rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex (fun p hp => ?_) (fun p q hp hpq => ?_)
  · simp only [FieldInterpretation.complex] at hp ⊢
    obtain ⟨-, him, hre⟩ := hp
    have hp0 : p ≠ 0 := fun h => by simp [h] at hre
    exact ⟨hp0, hp0⟩
  · simp only [FieldInterpretation.complex] at hp hpq ⊢
    obtain ⟨-, him, hre⟩ := hp
    simp only [Complex.zero_re] at hre
    have hpr : p = ((p.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    have hq : q ≠ 0 := right_ne_zero_of_mul hpq
    refine ⟨hq, ?_⟩
    rw [hpr, Complex.log_ofReal_mul hre hq, Complex.ofReal_log hre.le]

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution_holds_complex_integer_exponents : rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution, rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution_holds_real_integer_exponents : rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution, rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents
