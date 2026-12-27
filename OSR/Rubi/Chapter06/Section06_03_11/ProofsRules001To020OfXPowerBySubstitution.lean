module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_03_11.StatedRules001To020
public import OSR.Rubi.Chapter06.Section06_05_11.StatedRules001To018
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.Hyperbolic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 6.3.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem Section06_03_11.n_eq_inv_pos_int_of_tanh_root_subst_conditions (env : String → ℝ) (gs : ∀ g ∈ rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.conditions[0]! ∈ rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.conditions by simp [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution])
  have gp := gs _ (show rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.conditions[1]! ∈ rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.conditions by simp [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution])
  norm_num [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq_some_iff _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

theorem rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution_holds_real_integer_exponents : rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.Holds .real := by
  intro env guards t source
  have gi := guards _ (show rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.conditions[0]! ∈ rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.conditions by simp [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution])
  have gp := guards _ (show rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.conditions[1]! ∈ rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.conditions by simp [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution])
  norm_num [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution, Defined, eval, FieldInterpretation.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Toolkit.eq_one_of_int_of_inv_int hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substitutedValueAt FieldInterpretation.real env rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.substs "x" "I1" z = z := by
    norm_num [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution,substitutedValueAt,eval,FieldInterpretation.real,unit]
  constructor
  · intro i hi
    simp only [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined FieldInterpretation.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,FieldInterpretation.real,unit]
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.substs "x" "I1" t), Defined .real (Function.update env "x" u) rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution, Defined,eval,FieldInterpretation.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.integrals[0]! ∈ rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.integrals by simp [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substitutedValueAt .real env rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.substs "x" "I1" t)) rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.integrals[0]!.2) (substitutedValueAt .real env rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues, Defined,eval,FieldInterpretation.real,unit]
    · change HasDerivAt (fun v => eval .real (assignmentWithSubstitutedIntegralValues .real env ["I1"] rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.substs Φ "x" v) rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.result) (eval .real (Function.update env "x" t) rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.body) t
      simpa [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues,substitutedValueAt,eval,FieldInterpretation.real,unit] using d

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem Section06_03_11.n_eq_inv_pos_int_of_coth_root_subst_conditions (env : String → ℝ) (gs : ∀ g ∈ rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.conditions[0]! ∈ rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.conditions by simp [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution])
  have gp := gs _ (show rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.conditions[1]! ∈ rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.conditions by simp [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution])
  norm_num [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq_some_iff _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

theorem rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution_holds_real_integer_exponents : rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.Holds .real := by
  intro env guards t source
  have gi := guards _ (show rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.conditions[0]! ∈ rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.conditions by simp [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution])
  have gp := guards _ (show rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.conditions[1]! ∈ rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.conditions by simp [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution])
  norm_num [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution, Defined, eval, FieldInterpretation.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Toolkit.eq_one_of_int_of_inv_int hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substitutedValueAt FieldInterpretation.real env rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.substs "x" "I1" z = z := by
    norm_num [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution,substitutedValueAt,eval,FieldInterpretation.real,unit]
  constructor
  · intro i hi
    simp only [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined FieldInterpretation.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,FieldInterpretation.real,unit]
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.substs "x" "I1" t), Defined .real (Function.update env "x" u) rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution, Defined,eval,FieldInterpretation.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.integrals[0]! ∈ rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.integrals by simp [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substitutedValueAt .real env rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.substs "x" "I1" t)) rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.integrals[0]!.2) (substitutedValueAt .real env rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues, Defined,eval,FieldInterpretation.real,unit]
    · change HasDerivAt (fun v => eval .real (assignmentWithSubstitutedIntegralValues .real env ["I1"] rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.substs Φ "x" v) rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.result) (eval .real (Function.update env "x" t) rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.body) t
      simpa [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues,substitutedValueAt,eval,FieldInterpretation.real,unit] using d

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem Section06_03_11.n_eq_inv_pos_int_of_sech_root_subst_conditions (env : String → ℝ) (gs : ∀ g ∈ rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.conditions[0]! ∈ rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.conditions by simp [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution])
  have gp := gs _ (show rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.conditions[1]! ∈ rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.conditions by simp [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution])
  norm_num [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq_some_iff _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem Section06_03_11.n_eq_inv_pos_int_of_csch_root_subst_conditions (env : String → ℝ) (gs : ∀ g ∈ rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.conditions[0]! ∈ rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.conditions by simp [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution])
  have gp := gs _ (show rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.conditions[1]! ∈ rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.conditions by simp [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution])
  norm_num [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq_some_iff _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.3.11 #1: rewriting as another integral. -/
theorem rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.conditions
      rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.body rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.result
      rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.integrals rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.substs := by
  intro env hcs t hF
  simp [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨⟨hn1, hri1⟩, ⟨hn2, ho1⟩, hi1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hn2 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.tanh_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hrt := PowerAlgebraLaws.defined_and_pow_pow_inv_sub_one K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.tanh (c + d * x) :=
    ((hasDerivAt_fun_comp (f := fun x => c + d * x) (fc.cosh _) (((hasDerivAt_id' (P.pow t n)).const_mul
      _).const_add _)).continuousAt.eventually_ne hb20).mono
      fun _ hw => fc.tanh_of _ hw
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.tanh (c + d * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * x) (Toolkit.hasDerivAt_tanh_of_cosh_ne_zero fc hb20)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hb1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  simp only [fc.tanh_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.sinh (c + d * P.pow t n) *
    (I.fn UnaryOperation.cosh (c + d * P.pow t n))⁻¹)) p = W1 at *
  have hsc1 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * (sh1 * ch1⁻¹) = z3 at *
  field_simp

theorem rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution_holds_real : rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.HoldsForAllExponents .real :=
  rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution_holds_complex : rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

/-- 6.3.11 #2: rewriting as another integral. -/
theorem rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.conditions
      rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.body rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.result
      rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.integrals rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.substs := by
  intro env hcs t hF
  simp [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨⟨hn1, hri1⟩, ⟨hn2, ho1⟩, hi1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hn2 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.coth_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hrt := PowerAlgebraLaws.defined_and_pow_pow_inv_sub_one K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.coth (c + d * x) :=
    ((hasDerivAt_fun_comp (f := fun x => c + d * x) (fc.sinh _) (((hasDerivAt_id' (P.pow t n)).const_mul
      _).const_add _)).continuousAt.eventually_ne hb20).mono
      fun _ hw => fc.coth_of _ hw
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.coth (c + d * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * x) (Toolkit.hasDerivAt_coth_of_sinh_ne_zero fc hb20)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hb1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  simp only [fc.coth_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.cosh (c + d * P.pow t n) *
    (I.fn UnaryOperation.sinh (c + d * P.pow t n))⁻¹)) p = W1 at *
  have hsc1 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * (ch1 * sh1⁻¹) = z3 at *
  field_simp

theorem rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution_holds_real : rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.HoldsForAllExponents .real :=
  rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution_holds_complex : rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi06_03_11Rule005PowerOfLinearInTanhOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_03_11Rule005PowerOfLinearInTanhOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi06_03_11Rule005PowerOfLinearInTanhOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_03_11Rule005PowerOfLinearInTanhOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi06_03_11Rule006PowerOfLinearInCothOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_03_11Rule006PowerOfLinearInCothOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi06_03_11Rule006PowerOfLinearInCothOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_03_11Rule006PowerOfLinearInCothOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution.x rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution.conditions rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution.body rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution.result
      rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution.integrals rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution .real :=
  rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi06_03_11Rule009XPowerTimesPowerOfLinearInTanhOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution.x rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution.conditions rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution.body rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution.result
      rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution.integrals rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution .real :=
  rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi06_03_11Rule010XPowerTimesPowerOfLinearInCothOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction.conditions rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction.body rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction.result rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹
      * x) 1 (-1) 1 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m
      * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H4, hp4.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩,
      fun _ => FunctionHasDerivativeAt.tanh L.fn H6 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .tanh (c + d * X2) = X3 at *
  field_simp
  ring

theorem rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction_holds_real : rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction.HoldsForAllExponents .real := rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction_holds_complex : rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_03_11Rule011XPowerTimesSquareOfTanhOfBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction.conditions rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction.body rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction.result rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹
      * x) 1 (-1) 1 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m
      * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H4, hp4.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩,
      fun _ => FunctionHasDerivativeAt.coth L.fn H6 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .coth (c + d * X2) = X3 at *
  field_simp
  ring

theorem rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction_holds_real : rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction.HoldsForAllExponents .real := rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction_holds_complex : rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_03_11Rule012XPowerTimesSquareOfCothOfBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction.conditions rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction.body rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction.result rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨-, ⟨k1, rfl⟩, Ho1, rfl, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, ⟨H6, H7⟩, H8⟩, ⟨H9, -⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow x m * ((x ^ k1)⁻¹
      * x)) 1 (1 - k1) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow x m * (x ^ k1)⁻¹) 1 (-k1) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H7 H8 H10 ⊢
  have hp6 := L.shift (v := I.fn .sech (a + b
      * x ^ k1)) (e := p + -1) (r := P.pow (I.fn .sech (a + b * x ^ k1)) p * (I.fn .sech (a + b
      * x ^ k1))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp6.2]
  have hpq := L.pow_eq_of_zpow_eq (v := I.fn .tanh (a + b * x ^ k1)) (e := 1) (r := I.fn .tanh (a + b
      * x ^ k1)) 1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (zpow_one _)
  rw [hpq.2]
  refine ⟨⟨hp5.1, ⟨hp1.1, H7⟩, H8⟩, ⟨⟨⟨⟨hp2.1, ⟨hp1.1, H7⟩, H8⟩,
      mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)⟩, mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)⟩,
      fun _ => FunctionHasDerivativeAt.sech L.fn H7 rfl⟩, ?_⟩
  have hx1 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H5))
  have hx2 : I.fn .sech (a + b * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.fn .sech (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.fn .tanh (a + b * X2) = X5 at *
  field_simp
  ring

theorem rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction_holds_real : rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction.HoldsForAllExponents .real := rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction_holds_complex : rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction.conditions rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction.body rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction.result rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨-, ⟨k1, rfl⟩, Ho1, rfl, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, ⟨H6, H7⟩, H8⟩, ⟨H9, -⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow x m * ((x ^ k1)⁻¹
      * x)) 1 (1 - k1) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow x m * (x ^ k1)⁻¹) 1 (-k1) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H7 H8 H10 ⊢
  have hp6 := L.shift (v := I.fn .csch (a + b
      * x ^ k1)) (e := p + -1) (r := P.pow (I.fn .csch (a + b * x ^ k1)) p * (I.fn .csch (a + b
      * x ^ k1))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp6.2]
  have hpq := L.pow_eq_of_zpow_eq (v := I.fn .coth (a + b * x ^ k1)) (e := 1) (r := I.fn .coth (a + b
      * x ^ k1)) 1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (zpow_one _)
  rw [hpq.2]
  refine ⟨⟨hp5.1, ⟨hp1.1, H7⟩, H8⟩, ⟨⟨⟨⟨hp2.1, ⟨hp1.1, H7⟩, H8⟩,
      mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)⟩, mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)⟩,
      fun _ => FunctionHasDerivativeAt.csch L.fn H7 rfl⟩, ?_⟩
  have hx1 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H5))
  have hx2 : I.fn .csch (a + b * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.fn .csch (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.fn .coth (a + b * X2) = X5 at *
  field_simp
  ring

theorem rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction_holds_real : rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction.HoldsForAllExponents .real := rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction_holds_complex : rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
