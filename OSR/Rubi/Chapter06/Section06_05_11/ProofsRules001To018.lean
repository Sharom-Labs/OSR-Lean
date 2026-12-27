module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_05_11.StatedRules001To018
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.Hyperbolic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 6.5.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution_holds_real_integer_exponents : rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.Holds .real := by
  intro env guards t source
  have gi := guards _ (show rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.conditions[0]! ∈ rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.conditions by simp [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution])
  have gp := guards _ (show rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.conditions[1]! ∈ rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.conditions by simp [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution])
  norm_num [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution, Defined, eval, FieldInterpretation.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Toolkit.eq_one_of_int_of_inv_int hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substitutedValueAt FieldInterpretation.real env rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.substs "x" "I1" z = z := by
    norm_num [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution,substitutedValueAt,eval,FieldInterpretation.real,unit]
  constructor
  · intro i hi
    simp only [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined FieldInterpretation.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,FieldInterpretation.real,unit]
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.substs "x" "I1" t), Defined .real (Function.update env "x" u) rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution, Defined,eval,FieldInterpretation.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.integrals[0]! ∈ rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.integrals by simp [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substitutedValueAt .real env rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.substs "x" "I1" t)) rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.integrals[0]!.2) (substitutedValueAt .real env rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues, Defined,eval,FieldInterpretation.real,unit]
    · change HasDerivAt (fun v => eval .real (assignmentWithSubstitutedIntegralValues .real env ["I1"] rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.substs Φ "x" v) rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.result) (eval .real (Function.update env "x" t) rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.body) t
      simpa [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues,substitutedValueAt,eval,FieldInterpretation.real,unit] using d

theorem rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution_holds_real_integer_exponents : rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.Holds .real := by
  intro env guards t source
  have gi := guards _ (show rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.conditions[0]! ∈ rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.conditions by simp [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution])
  have gp := guards _ (show rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.conditions[1]! ∈ rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.conditions by simp [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution])
  norm_num [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution, Defined, eval, FieldInterpretation.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Toolkit.eq_one_of_int_of_inv_int hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substitutedValueAt FieldInterpretation.real env rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.substs "x" "I1" z = z := by
    norm_num [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution,substitutedValueAt,eval,FieldInterpretation.real,unit]
  constructor
  · intro i hi
    simp only [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined FieldInterpretation.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,FieldInterpretation.real,unit]
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.substs "x" "I1" t), Defined .real (Function.update env "x" u) rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution, Defined,eval,FieldInterpretation.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.integrals[0]! ∈ rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.integrals by simp [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substitutedValueAt .real env rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.substs "x" "I1" t)) rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.integrals[0]!.2) (substitutedValueAt .real env rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues, Defined,eval,FieldInterpretation.real,unit]
    · change HasDerivAt (fun v => eval .real (assignmentWithSubstitutedIntegralValues .real env ["I1"] rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.substs Φ "x" v) rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.result) (eval .real (Function.update env "x" t) rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.body) t
      simpa [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues,substitutedValueAt,eval,FieldInterpretation.real,unit] using d

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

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

/-- 6.5.11 #1: rewriting as another integral. -/
theorem rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.conditions
      rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.body rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.result
      rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.integrals rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.substs := by
  intro env hcs t hF
  simp [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨⟨hn1, hri1⟩, ⟨hn2, ho1⟩, hi1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hn2 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hrt := PowerAlgebraLaws.defined_and_pow_pow_inv_sub_one K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.sech (c + d * x) :=
    ((hasDerivAt_fun_comp (f := fun x => c + d * x) (fc.cosh _) (((hasDerivAt_id' (P.pow t n)).const_mul
      _).const_add _)).continuousAt.eventually_ne hb20).mono
      fun _ hw => fc.sech_of _ hw
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.sech (c + d * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * x) (Toolkit.hasDerivAt_fieldInterpretation_sech fc hb20)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hb1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  simp only [fc.sech_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.cosh (c + d * P.pow t n))⁻¹) p = W1 at *
  have hsc1 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * ch1⁻¹ = z3 at *
  field_simp

theorem rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution_holds_real : rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.HoldsForAllExponents .real :=
  rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution_holds_complex : rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

/-- 6.5.11 #2: rewriting as another integral. -/
theorem rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.conditions
      rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.body rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.result
      rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.integrals rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.substs := by
  intro env hcs t hF
  simp [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨⟨hn1, hri1⟩, ⟨hn2, ho1⟩, hi1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hn2 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hrt := PowerAlgebraLaws.defined_and_pow_pow_inv_sub_one K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.csch (c + d * x) :=
    ((hasDerivAt_fun_comp (f := fun x => c + d * x) (fc.sinh _) (((hasDerivAt_id' (P.pow t n)).const_mul
      _).const_add _)).continuousAt.eventually_ne hb20).mono
      fun _ hw => fc.csch_of _ hw
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.csch (c + d * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * x) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hb20)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hb1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  simp only [fc.csch_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.sinh (c + d * P.pow t n))⁻¹) p = W1 at *
  have hsc1 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * sh1⁻¹ = z3 at *
  field_simp

theorem rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution_holds_real : rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.HoldsForAllExponents .real :=
  rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution_holds_complex : rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.5.11 #3: rewriting as the same integral. -/
theorem rubi06_05_11Rule003PowerOfLinearInSechOfBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_05_11Rule003PowerOfLinearInSechOfBinomialUnevaluated.conditions
      rubi06_05_11Rule003PowerOfLinearInSechOfBinomialUnevaluated.body rubi06_05_11Rule003PowerOfLinearInSechOfBinomialUnevaluated.result
      rubi06_05_11Rule003PowerOfLinearInSechOfBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_05_11Rule003PowerOfLinearInSechOfBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi06_05_11Rule003PowerOfLinearInSechOfBinomialUnevaluated_holds_real : rubi06_05_11Rule003PowerOfLinearInSechOfBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi06_05_11Rule003PowerOfLinearInSechOfBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_05_11Rule003PowerOfLinearInSechOfBinomialUnevaluated_holds_complex : rubi06_05_11Rule003PowerOfLinearInSechOfBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_05_11Rule003PowerOfLinearInSechOfBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 6.5.11 #4: rewriting as the same integral. -/
theorem rubi06_05_11Rule004PowerOfLinearInCschOfBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_05_11Rule004PowerOfLinearInCschOfBinomialUnevaluated.conditions
      rubi06_05_11Rule004PowerOfLinearInCschOfBinomialUnevaluated.body rubi06_05_11Rule004PowerOfLinearInCschOfBinomialUnevaluated.result
      rubi06_05_11Rule004PowerOfLinearInCschOfBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_05_11Rule004PowerOfLinearInCschOfBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi06_05_11Rule004PowerOfLinearInCschOfBinomialUnevaluated_holds_real : rubi06_05_11Rule004PowerOfLinearInCschOfBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi06_05_11Rule004PowerOfLinearInCschOfBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_05_11Rule004PowerOfLinearInCschOfBinomialUnevaluated_holds_complex : rubi06_05_11Rule004PowerOfLinearInCschOfBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_05_11Rule004PowerOfLinearInCschOfBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 6.5.11 #11: rewriting as the same integral. -/
theorem rubi06_05_11Rule011XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_05_11Rule011XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated.conditions
      rubi06_05_11Rule011XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated.body rubi06_05_11Rule011XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated.result
      rubi06_05_11Rule011XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_05_11Rule011XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi06_05_11Rule011XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated_holds_real : rubi06_05_11Rule011XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi06_05_11Rule011XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_05_11Rule011XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated_holds_complex : rubi06_05_11Rule011XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_05_11Rule011XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 6.5.11 #12: rewriting as the same integral. -/
theorem rubi06_05_11Rule012XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_05_11Rule012XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated.conditions
      rubi06_05_11Rule012XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated.body rubi06_05_11Rule012XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated.result
      rubi06_05_11Rule012XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_05_11Rule012XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi06_05_11Rule012XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated_holds_real : rubi06_05_11Rule012XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi06_05_11Rule012XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_05_11Rule012XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated_holds_complex : rubi06_05_11Rule012XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_05_11Rule012XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi06_05_11Rule005PowerOfLinearInSechOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_05_11Rule005PowerOfLinearInSechOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi06_05_11Rule005PowerOfLinearInSechOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_05_11Rule005PowerOfLinearInSechOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi06_05_11Rule006PowerOfLinearInCschOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_05_11Rule006PowerOfLinearInCschOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi06_05_11Rule006PowerOfLinearInCschOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_05_11Rule006PowerOfLinearInCschOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.x rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.conditions rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.body rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.result
      rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.integrals rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution .real :=
  rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.x rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.conditions rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.body rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.result
      rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.integrals rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution .real :=
  rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction.conditions rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction.body rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction.result rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, ⟨H7, H8⟩, H9⟩, H10, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow x m * ((x ^ k1)⁻¹
      * x)) 1 (1 - k1) H6 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H6 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow x m * (x ^ k1)⁻¹) 1 (-k1) H6 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H8 H9 H11 ⊢
  have hp6 := L.shift (v := I.fn .sech (a + b * x ^ k1)) (e := p + -1
      * 1) (r := P.pow (I.fn .sech (a + b * x ^ k1)) p * (I.fn .sech (a + b
      * x ^ k1))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := I.fn .sech (a + b * x ^ k1)) (e := p + -1
      * 1 + -1) (r := P.pow (I.fn .sech (a + b * x ^ k1)) p * (I.fn .sech (a + b
      * x ^ k1) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp6.2, hp7.2]
  have hn1 : b * (k1 : 𝕜) * (p + -1 * 1) ≠ 0 := by
    rw [show b * (k1 : 𝕜) * (p + -1 * 1) = (p - 1) * b * (k1 : 𝕜) by ring]
    exact mul_ne_zero (mul_ne_zero ((sub_ne_zero.2 H1)) (H3)) (H4)
  refine ⟨⟨hp5.1, ⟨hp1.1, H8⟩, hp6.1⟩, ⟨⟨⟨⟨hp2.1, ⟨hp1.1, H8⟩, hp6.1⟩, hn1⟩, hn1⟩,
      fun _ => FunctionHasDerivativeAt.sech L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (I.fn .sech (a + b * x ^ k1)) p * P.pow x m) / I.fn .sech (a + b
      * x ^ k1)) (tanh_eq_sinh_mul_sech L.fn (a + b * x ^ k1)) ?_
  have hx1 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx2 : I.fn .sech (a + b * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn2 : p + -1 * 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.fn .sech (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.fn .sinh (a + b * X2) = X5 at *
  generalize I.fn .tanh (a + b * X2) = X6 at *
  generalize eD1 : p + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction_holds_real : rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction.HoldsForAllExponents .real := rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction_holds_complex : rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction.conditions rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction.body rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction.result rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, ⟨H7, H8⟩, H9⟩, H10, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow x m * ((x ^ k1)⁻¹
      * x)) 1 (1 - k1) H6 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H6 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow x m * (x ^ k1)⁻¹) 1 (-k1) H6 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H8 H9 H11 ⊢
  have hp6 := L.shift (v := I.fn .csch (a + b * x ^ k1)) (e := p + -1
      * 1) (r := P.pow (I.fn .csch (a + b * x ^ k1)) p * (I.fn .csch (a + b
      * x ^ k1))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := I.fn .csch (a + b * x ^ k1)) (e := p + -1
      * 1 + -1) (r := P.pow (I.fn .csch (a + b * x ^ k1)) p * (I.fn .csch (a + b
      * x ^ k1) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp6.2, hp7.2]
  have hn1 : b * (k1 : 𝕜) * (p + -1 * 1) ≠ 0 := by
    rw [show b * (k1 : 𝕜) * (p + -1 * 1) = (p - 1) * b * (k1 : 𝕜) by ring]
    exact mul_ne_zero (mul_ne_zero ((sub_ne_zero.2 H1)) (H3)) (H4)
  refine ⟨⟨hp5.1, ⟨hp1.1, H8⟩, hp6.1⟩, ⟨⟨⟨⟨hp2.1, ⟨hp1.1, H8⟩, hp6.1⟩, hn1⟩, hn1⟩,
      fun _ => FunctionHasDerivativeAt.csch L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (I.fn .csch (a + b * x ^ k1)) p * P.pow x m) / I.fn .csch (a + b
      * x ^ k1)) (coth_eq_cosh_mul_csch L.fn (a + b * x ^ k1)) ?_
  have hx1 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx2 : I.fn .csch (a + b * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn2 : p + -1 * 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.fn .csch (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.fn .cosh (a + b * X2) = X5 at *
  generalize I.fn .coth (a + b * X2) = X6 at *
  generalize eD1 : p + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction_holds_real : rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction.HoldsForAllExponents .real := rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction_holds_complex : rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
