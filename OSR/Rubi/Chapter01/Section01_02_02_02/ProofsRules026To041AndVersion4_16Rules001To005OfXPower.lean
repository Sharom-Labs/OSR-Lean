module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
public import OSR.Toolkit.ReductionFormula
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules014To016OfQuarticTrinomialPower
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.QuadraticRadicands
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction with NeQ[Multiply[a, d, Add[m, 1]], 0]; NeQ[Multiply[a, Power[d, 2]], 0] (numerically checked) -/
def rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.int 0)]
  priority := 9048
  description := "rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction with NeQ[Multiply[a, d, Add[m, 1]], 0]; NeQ[Multiply[a, Power[d, 2]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:17" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#17"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.2.2 #17** with `a d (m + 1) ≠ 0` and `a d² ≠ 0`: `(a + b x² + c x⁴) - x² (b + c x²) = a`. -/
theorem rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate.conditions rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate.body rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate.result rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "a" * env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : env "a" * env "d" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hgm := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate, Defined, eval, hkm] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hk0 : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkm2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate.body →
      env "d" * w ≠ 0 ∧ (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0 := by
    intro w h
    simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate, Defined, eval, hkm, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one] at h
    have h1 := h.1 (by omega)
    refine ⟨?_, ?_⟩ <;> first | exact h.2 | (simp only [ne_eq, mul_eq_zero, not_or]; tauto) | tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hd0, hQ0⟩ := hD w hw
    have hd0' := hd0
    simp only [ne_eq, mul_eq_zero, not_or] at hd0'
    simp [Defined, eval, hkm2, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one, hd0', hQ0]
    first | done | omega | tauto
  · filter_upwards [hF] with w hw
    obtain ⟨hd0, hQ0⟩ := hD w hw
    have hd0' := hd0
    simp only [ne_eq, mul_eq_zero, not_or] at hd0'
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true] at hW1' hW2'
    simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hd0']
    first | done | tauto | simp_all
  · simp only [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ (k + 2) * (env "b" + env "c" * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4)⁻¹) t := by
      convert hΦ using 1
      simp [eval, hkm2, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate.body = (env "d" * t) ^ k * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4)⁻¹ := by
      simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate, eval, hkm, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one]
    set u1 := (env "a" * env "d" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "a" * env "d" ^ 2)⁻¹ with hu2_def
    have hU1 : env "a" * env "d" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "a" * env "d" ^ 2 * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate.result) =
        fun w => (env "d" * w) ^ (k + 1) * u1 + -1 * u2 * Φ "I1" w := by
      funext w
      simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate, eval, assignmentWithIntegralValues, hkm1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu1_def, hu2_def]
      try ring
    rw [hfun, hEF]
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl ht.1)) ((hasDerivAt_id' t).const_mul (env "d"))).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hFs : (env "d" * t) ^ (k + 2) = (env "d" * t) ^ k * (env "d" * t) ^ 2 := by
      rw [zpow_add₀ ht.1]; norm_cast
    rw [hFs]
    have hA : (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    generalize (env "d" * t) ^ k = C
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4)⁻¹ = Ai at hA ⊢
    clear_value u1 u2
    simp only [hm] at hU1 ⊢
    push_cast
    linear_combination C * ((-(((k : 𝕜) + 1) * env "d" * u1)) * hA +
      (Ai * (1 + t ^ 2 * (env "b" + env "c" * t ^ 2) * env "d" ^ 2 * u2)) * hU1 +
      (-(Ai * t ^ 2 * (env "b" + env "c" * t ^ 2) * (((k : 𝕜) + 1) * env "d" * u1))) * hU2)

theorem rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate.Holds .real :=
  rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate.Holds .complex :=
  rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.2 #2: rewriting as the same integral. -/
theorem rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluated.conditions
      rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluated.body rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluated.result
      rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluated_holds_real : rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluated_holds_complex : rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1222r4` with the conditions `a ≠ 0` and `p + 1 ≠ 0`. -/
def rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate : CalculusRule :=
  { rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm with
    id := rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "p"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5)) (.int 0),
    .ne (.var "p") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))] ++ [.ne (.var "a") (.int 0), .ne
      (.app2 .add (.var "p") (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #4: closed form. -/
theorem rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate.conditions
      rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate.body
        rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate, rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, -, he2, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬2 * p + 1 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hbb.self_of_nhds (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : 2 * p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate_holds_real : rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate_holds_complex : rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.2 #28: the square root of the quartic is a product of two square roots. -/
theorem rubi01_02_02_02Rule034XSquaredOverSqrtQuarticTrinomialRewriting_holds_real : rubi01_02_02_02Rule034XSquaredOverSqrtQuarticTrinomialRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_02_02Rule034XSquaredOverSqrtQuarticTrinomialRewriting.conditions
    rubi01_02_02_02Rule034XSquaredOverSqrtQuarticTrinomialRewriting.body rubi01_02_02_02Rule034XSquaredOverSqrtQuarticTrinomialRewriting.result
      rubi01_02_02_02Rule034XSquaredOverSqrtQuarticTrinomialRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_02_02Rule034XSquaredOverSqrtQuarticTrinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, real_pow_defined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, real_root_defined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (Toolkit.base_ne_zero_of_neg_one_power id h)
  have hs := hp.mono fun x h => quartic_factors_pos_and_sqrt_mul_eq hc hd h
  have hr : (0 : ℝ) ≤ b ^ 2 + -(4 * a * c) := hd.le
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs] with x h
    exact Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  rw [he]
  field_simp

theorem rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion.body rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion.result rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨ha, h1⟩, hr⟩ := hc
  obtain ⟨hW, hW0⟩ := hF
  refine ⟨⟨⟨hW, hW0⟩, ⟨ha, h1⟩, hW, hW0⟩, ⟨⟨⟨ha, h1⟩, hr⟩, ⟨ha, h1⟩, hr⟩, ?_⟩
  generalize I.root (c * a⁻¹) 2 = r at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = W at *
  field_simp
  ring

theorem rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion.conditions rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion.body rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion.result rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have h1 : I.rootDefined (a * c⁻¹) 2 := by tauto
  have hc0 : c ≠ 0 := by tauto
  have hT : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by tauto
  exact ⟨by tauto, by ring⟩

theorem rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion.heads rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion.heads rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution) rfl []
    (by simp [rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution, rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution]) (by simp)
    rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution) rfl []
    (by simp [rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution, rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution]) (by simp)
    rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction_holds_complex_integer_exponents : rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.int 0))]
    (by simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction, rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction_holds_real_integer_exponents : rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.int 0))]
    (by simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction, rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm_holds_complex : rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .add (.var "p") (.int 1)) (.int 0))]
    (by simp [rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm, rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.nint (.var "p")) (by simp [rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5)) (.int 0)) (by simp [rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm])
      have h2 := h (.ne (.var "p") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm_holds_real : rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .add (.var "p") (.int 1)) (.int 0))]
    (by simp [rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm, rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.nint (.var "p")) (by simp [rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5)) (.int 0)) (by simp [rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm])
      have h2 := h (.ne (.var "p") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_02Version4_16Rule005XPowerTimesQuarticTrinomialPowerSubstitution_holds_complex : rubi01_02_02_02Version4_16Rule005XPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution) rfl []
    (by simp [rubi01_02_02_02Version4_16Rule005XPowerTimesQuarticTrinomialPowerSubstitution, rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution]) (by simp)
    rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_02Version4_16Rule005XPowerTimesQuarticTrinomialPowerSubstitution_holds_real : rubi01_02_02_02Version4_16Rule005XPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution) rfl []
    (by simp [rubi01_02_02_02Version4_16Rule005XPowerTimesQuarticTrinomialPowerSubstitution, rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution]) (by simp)
    rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_real.off_all_cuts_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion.body rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion.result rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H3, Hr1, -⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨H4, H5⟩, Hr1, H4, H5⟩, ⟨⟨Hr1,
      mul_ne_zero (by norm_num) (H3)⟩, mul_ne_zero (by norm_num) (H3)⟩, ?_⟩
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  field_simp
  ring

theorem rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_02Rule039XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion.body rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion.result rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H3, Hr1, -⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨H4, H5⟩, Hr1, H4, H5⟩, ⟨⟨Hr1,
      mul_ne_zero (by norm_num) (H3)⟩, mul_ne_zero (by norm_num) (H3)⟩, ?_⟩
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  field_simp
  ring

theorem rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_02Rule040XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.2.2 #26, with b^2 - 4 a c ≥ 0. -/
def rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .mul (.var "b") (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.int 1))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .mul (.var "b") (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ge (.var "m") (.int 2),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202250
  description := "RUBI 1.2.2.2 #26"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:26" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#26"

theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionNondegenerate.conditions rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionNondegenerate.body rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionNondegenerate.result rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, -, H2, H3, H4, H5, Hg1⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + -1 * 2) (r := P.pow (d * x) m * ((d
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H7)
  have hn2 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn3 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2) * (b + 2 * c
        * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn5 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2)
        * (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  refine ⟨⟨⟨hp1.1, (L.rootDefined_of_nonneg _ Hg1), hn3⟩, hp1.1, (L.rootDefined_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.rootDefined_of_nonneg _ Hg1), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩,
      (L.rootDefined_of_nonneg _ Hg1), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩, ?_⟩
  have hn8 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination d * h)
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow (d * x) m = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + X2 * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- Rubi 4.17.3.0 1.2.2.2 #33, with b^2 - 4 a c ≥ 0. -/
def rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202251
  description := "Rubi 4.17.3.0 1.2.2.2 #33"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#33"

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionNondegenerate.conditions rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionNondegenerate.body rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionNondegenerate.result rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H8)
  have hn2 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2)
        * (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2) * (b + 2 * c
        * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  refine ⟨⟨⟨H7, (L.rootDefined_of_nonneg _ Hg1), hn3⟩, H7, (L.rootDefined_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.rootDefined_of_nonneg _ Hg1), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩,
      (L.rootDefined_of_nonneg _ Hg1), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow (d * x) m = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X2 * 2⁻¹ + c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction.conditions rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction.body rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction.result rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + -1 * 3) (r := P.pow (d * x) m * ((d
      * x) ^ 3)⁻¹) 1 (-3) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * x) (e := m + -1 * 3 + -1) (r := P.pow (d * x) m * ((d
      * x) ^ 4)⁻¹) 1 (-4) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * x) (e := m + -1 * 4) (r := P.pow (d * x) m * ((d
      * x) ^ 4)⁻¹) 1 (-4) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hn1 : m - 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : c * (m + -1 * 3) ≠ 0 := by
    rw [show c * (m + -1 * 3) = (m - 3) * c by ring]
    exact mul_ne_zero (hn1) (H5)
  refine ⟨⟨hp3.1, H7⟩, ⟨⟨hp1.1, hn2⟩, H5⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination d * h)
  have hn4 : m + -1 * 3 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize eD1 : m + -1 * 3 = D1 at *
  generalize eD2 : a + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction_holds_real : rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction.HoldsForAllExponents .real := rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction_holds_complex : rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion.conditions rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion.body rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion.result rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hd, hr0⟩ := hc
  obtain ⟨⟨⟨hc0, hq⟩, -⟩, hr⟩ := id hd
  obtain ⟨hm, hF⟩ := hF
  have hs1 := L.root_sq _ hq
  have hs2 := L.root_sq _ hr
  have hm' := L.shift 1 (-3) hm rfl (e := m + -1 * 3) (by push_cast; ring) rfl
  generalize I.root (2 * I.root (a * c⁻¹) 2 + -1 * b * c⁻¹) 2 = r at *
  generalize I.root (a * c⁻¹) 2 = q at *
  have hf : a + b * x ^ 2 + c * x ^ 4 = c * ((q + -1 * r * x + x ^ 2) * (q + r * x + x ^ 2)) := by
    have h1 : c * (a * c⁻¹) = a := by field_simp
    have h2 : c * (b * c⁻¹) = b := by field_simp
    linear_combination -h1 - x ^ 2 * h2 - c * hs1 + c * x ^ 2 * hs2
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have h2c := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hr0
  refine ⟨?_, ⟨⟨hd, h2c⟩, hd, h2c⟩, ?_⟩
  · exact ⟨⟨⟨hm'.1, ⟨hc0, hq⟩, hd⟩, ⟨⟨hc0, hq⟩, hd⟩, hf2⟩, ⟨hm'.1, ⟨hc0, hq⟩, hd⟩, ⟨⟨hc0, hq⟩, hd⟩, hf1⟩
  have hx := L.pow.ne_zero _ _ hm
  rw [hm'.2]
  clear hd h2c hs1 hs2 hf hm' hF hm
  generalize P.pow x m = X at *
  generalize e1 : q + -1 * r * x + x ^ 2 = D1 at *
  generalize e2 : q + r * x + x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_real : rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion.conditions rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion.body rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion.result rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hd, hr0⟩ := hc
  obtain ⟨⟨⟨hc0, hq⟩, -⟩, hr⟩ := id hd
  obtain ⟨hm, hF⟩ := hF
  have hs1 := L.root_sq _ hq
  have hs2 := L.root_sq _ hr
  have hm' := L.shift 1 (-1) hm rfl (e := m + -1 * 1) (by push_cast; ring) rfl
  generalize I.root (2 * I.root (a * c⁻¹) 2 + -1 * b * c⁻¹) 2 = r at *
  generalize I.root (a * c⁻¹) 2 = q at *
  have hf : a + b * x ^ 2 + c * x ^ 4 = c * ((q + -1 * r * x + x ^ 2) * (q + r * x + x ^ 2)) := by
    have h1 : c * (a * c⁻¹) = a := by field_simp
    have h2 : c * (b * c⁻¹) = b := by field_simp
    linear_combination -h1 - x ^ 2 * h2 - c * hs1 + c * x ^ 2 * hs2
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have h2c := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hr0
  refine ⟨?_, ⟨⟨hd, h2c⟩, hd, h2c⟩, ?_⟩
  · exact ⟨⟨hm'.1, ⟨⟨hc0, hq⟩, hd⟩, hf1⟩, hm'.1, ⟨⟨hc0, hq⟩, hd⟩, hf2⟩
  have hx := L.pow.ne_zero _ _ hm
  rw [hm'.2]
  clear hd h2c hs1 hs2 hf hm' hF hm
  generalize P.pow x m = X at *
  generalize e1 : q + -1 * r * x + x ^ 2 = D1 at *
  generalize e2 : q + r * x + x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion_holds_real : rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

end


section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Use the absolute values only in the two new factor radicands. -/
def rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAbsoluteValueForm : CalculusRule := { rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1)))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1)))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))) (.int 2))) (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  description := "RUBI 1.2.2.2 #36, with absolute values" }

def rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = c = 1`, near `x = 2`. -/
theorem rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAbsoluteValueForm, rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewriting] at hc ⊢
  read_real at hc ⊢
  simp only [show ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) from fun z => Real.rpow_natCast z 2,
    show ∀ z : ℝ, z ^ (4 : ℝ) = z ^ (4 : ℕ) from fun z => Real.rpow_natCast z 4] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at hc ⊢
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by assumption
  have c0 : c ≠ 0 := by assumption
  have hD : 0 ≤ b ^ 2 + -1 * 4 * a * c := by assumption
  have hq := Real.sq_sqrt hD
  generalize √(b ^ 2 + -1 * 4 * a * c) = q at *
  obtain ⟨n1, n2, fac⟩ := quartic_unit_factors a0 c0 hq
  refine ⟨(√|a|)⁻¹, .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  have hR : √(a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by first | assumption | (apply right_ne_zero_of_mul; assumption)
  have hT := Real.sqrt_ne_zero'.1 hR
  obtain ⟨p1, p2, hK⟩ := sqrt_abs_mul_sqrt_abs_mul_inv_sqrt_of_pos (fac x) hT
  have r1 := (Real.sqrt_pos.2 p1).ne'
  have r2 := (Real.sqrt_pos.2 p2).ne'
  have p1 := p1.le
  have p2 := p2.le
  refine ⟨?_, ?_, hK, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto)
  · rw [← hK]
    have e : √|1 + 2 * c * x ^ 2 * (b + -1 * q)⁻¹| * √|1 + 2 * c * x ^ 2 * (b + q)⁻¹| * (√(a + b * x ^ 2 + c * x ^ 4))⁻¹ * (√|1 + 2 * c * x ^ 2 * (b + -1 * q)⁻¹| * √|1 + 2 * c * x ^ 2 * (b + q)⁻¹|)⁻¹ = (√(a + b * x ^ 2 + c * x ^ 4))⁻¹ := by
      rw [mul_comm _ (√(a + b * x ^ 2 + c * x ^ 4))⁻¹, mul_assoc, mul_inv_cancel₀ (mul_ne_zero r1 r2), mul_one]
    simp only [mul_inv] at e ⊢
    linear_combination (x ^ 2) * e

/-- Keep the printed formula and avoid the cuts of the two new radicands. -/
def rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1))))), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))]
  description := "Even quartic square-root factorization away from the two new cuts" }

def rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = 1`, `c = -1`, near `x = 1/2`. -/
theorem rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have rootD := complex_root_two_defined_iff E
  have K := L.pow
  have p4 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 4 = z ^ 4 := by simpa using K.pow_int z 4
  have hF := hF.self_of_nhds
  simp only [rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts, rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [K.pow_neg_one, K.pow_two, p4, rootD] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨a0, c0, _, hD⟩ := hc
  have hq := L.root_sq _ ((rootD _).2 hD)
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  obtain ⟨n1, n2, fac⟩ := quartic_unit_factors a0 c0 hq
  casesm* _ ∧ _
  have hR : I.root (a + b * t ^ 2 + c * t ^ 4) 2 ≠ 0 := by first | assumption | exact right_ne_zero_of_mul (by assumption)
  have hW : I.rootDefined (a + b * t ^ 2 + c * t ^ 4) 2 := (rootD _).2 (by assumption)
  have w0 : a + b * t ^ 2 + c * t ^ 4 ≠ 0 := fun z => hR ((pow_eq_zero_iff two_ne_zero).1 ((L.root_sq _ hW).trans z))
  refine ⟨⟨⟨.of_forall fun v => ?_, hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv n1 (mul_ne_zero two_ne_zero c0)⟩,
    .of_forall fun v => ?_, hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv n2 (mul_ne_zero two_ne_zero c0)⟩, fun ⟨s1, s2⟩ => ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial
  · repeat' apply And.intro
    all_goals first | assumption | trivial
  have hU : I.rootDefined (1 + 2 * c * t ^ 2 * (b + -1 * q)⁻¹) 2 := (rootD _).2 (.inl s1)
  have hV : I.rootDefined (1 + 2 * c * t ^ 2 * (b + q)⁻¹) 2 := (rootD _).2 (.inl s2)
  have r1 := (L.root_sq_eq_and_root_ne_zero ⟨hU, Complex.slitPlane_ne_zero s1⟩).2.2.2
  have r2 := (L.root_sq_eq_and_root_ne_zero ⟨hV, Complex.slitPlane_ne_zero s2⟩).2.2.2
  refine ⟨?_, ?_, L.hasDerivAt_root_product_div_root_eq_zero a0
    (hasDerivAt_quartic_unit_factor c _ t) (hasDerivAt_quartic_unit_factor c _ t)
    (hasDerivAt_even_quartic a b c t) hU hV hW w0 fac, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *; tauto)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *; tauto)
  · have hcancel (A B W : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) : A * B * W⁻¹ * (A * B)⁻¹ = W⁻¹ := by
      rw [mul_comm _ W⁻¹, mul_assoc, mul_inv_cancel₀ (mul_ne_zero hA hB), mul_one]
    have heq := congrArg (fun z : ℂ => (t ^ 2) * z) (hcancel _ _ (I.root (a + b * t ^ 2 + c * t ^ 4) 2) r1 r2)
    simp only [mul_inv] at heq ⊢
    linear_combination heq

end

end OSR.Rubi
