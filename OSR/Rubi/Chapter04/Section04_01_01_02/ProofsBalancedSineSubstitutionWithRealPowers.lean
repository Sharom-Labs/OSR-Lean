module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # The balanced sine substitution on the domain of its two real powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The conjugate powers are defined when the offset is positive or the written half order is an integer. -/
def rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains : CalculusRule where
  id := "integration.rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))))]
  substs := [("I1", (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["g", "e", "f", "p", "a", "b", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2))
      (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .ne (.var "f") (.int 0),
      .or (.gt (.var "a") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1)))))]
  priority := 203892
  description := "RUBI 4.1.1.2 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:23" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#23"

private theorem rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains.conditions rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1))))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1)))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains.conditions F' rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains.result
      rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains.integrals rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (g * I.cos (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (a + b * I.sin (e + f * x)) ((p + 1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  have z2 : P.powDefined (a + -1 * b * I.sin (e + f * x)) ((p + 1) * 2⁻¹) := by assumption
  have zn2 := L.pow.ne_zero _ _ z2
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 1 (p + 1) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (-1) (m + (p + -1) * 2⁻¹) h2 z1 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  obtain ⟨d2, e2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) ((p + -1) * 2⁻¹) z2 z2 (by push_cast; ring)
  have f2 := L.alg.ne_zero _ _ d2
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by assumption
  have p1 : ¬f = 0 := by assumption
  have p2 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using rel0
    exact n2 (by simp [ha, hb])
  have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gz1 := L.alg.ne_zero _ _ z1
  have gz2 := L.alg.ne_zero _ _ z2
  constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try rw [e2]
     generalize P.pow (g * I.cos (e + f * x)) (p) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q1 at *
     generalize P.pow (a + b * I.sin (e + f * x)) ((p + 1) * 2⁻¹) = Q2 at *
     generalize P.pow (a + -1 * b * I.sin (e + f * x)) ((p + 1) * 2⁻¹) = Q3 at *
     generalize hB2 : a + -1 * b * I.sin (e + f * x) = B2 at *
     generalize hB1 : a + b * I.sin (e + f * x) = B1 at *
     generalize hB0 : g * I.cos (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     first
       | done
       | (clear * - q0 rel0 cc0 cs0 hB0 hB1 hB2; grind))
  all_goals first
    | assumption
    | exact fun ha => p2 (by simpa [ha] using rel0)
    | exact .inl (mul_ne_zero gh1 gh2)

theorem rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains_holds_real : rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains_holds_of_laws L nonzeroDerivativeMapsAreOpen_real ?_
  intro env hc x hF
  refine ⟨hF, rfl, ?_⟩
  have hF := hF.self_of_nhds
  slope_values [rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains] at hc hF ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains]
  obtain ⟨hbal, _, horder⟩ := hc
  let S := FieldInterpretation.real.sin (env "e" + env "f" * x)
  let C := FieldInterpretation.real.cos (env "e" + env "f" * x)
  have hcos := right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1)
  change C ≠ 0 at hcos
  have ha : env "a" ≠ 0 := by
    intro he
    have hb : env "b" = 0 := by simpa [he] using hbal
    exact (L.pow.ne_zero _ _ hF.2) (by simp [he, hb])
  have he : (env "a" + env "b" * S) * (env "a" + -1 * env "b" * S) = env "a" ^ 2 * C ^ 2 := by
    linear_combination S ^ 2 * hbal - env "a" ^ 2 * L.fn.sq (env "e" + env "f" * x)
  have hp : 0 < (env "a" + env "b" * S) * (env "a" + -1 * env "b" * S) := by
    rw [he]
    exact mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hcos)
  change PowerExtension.real.powDefined (env "a" + env "b" * S) ((env "p" + 1) * 2⁻¹) ∧
    PowerExtension.real.powDefined (env "a" + -1 * env "b" * S) ((env "p" + 1) * 2⁻¹)
  rcases horder with hpos | ⟨k, hk⟩
  · change 0 < env "a" at hpos
    obtain h | h := mul_pos_iff.mp hp
    · exact ⟨.inl h.1, .inl h.2⟩
    · exfalso
      linarith [h.1, h.2]
  · rw [hk]
    exact ⟨L.pow.int_defined _ k (left_ne_zero_of_mul hp.ne'),
      L.pow.int_defined _ k (right_ne_zero_of_mul hp.ne')⟩

end OSR.Rubi
