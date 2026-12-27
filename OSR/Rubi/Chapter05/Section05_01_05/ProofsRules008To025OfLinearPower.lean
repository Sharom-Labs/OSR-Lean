module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_01_05.Lemmas.LeftFactors
import OSR.SymbolicDerivative.IntervalBounds
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.Substitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option linter.unusedSimpArgs false

theorem Section05_01_05.m_eq_pos_int_of_arccos_affine_subst_conditions (env : String → ℝ) (gs : ∀ g ∈ rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.conditions, g.Holds .real env) :
    ∃ m : ℤ, 0 < m ∧ env "m"=(m:ℝ) := by
  have gi := gs _ (show rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.conditions[0]! ∈ rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.conditions by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution])
  have gh := gs _ (show rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.conditions[1]! ∈ rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.conditions by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution])
  norm_num [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution,Condition.Holds,Defined,eval,FieldInterpretation.real] at gi gh
  obtain ⟨m,hm⟩ := gi
  have e := (intValue?_eq_some_iff _ _).1 hm
  exact ⟨m,by exact_mod_cast (show (0:ℝ)<(m:ℝ) by rwa [←e]),e⟩

end

section
open OSR OSR.Calculus

def rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate : CalculusRule := {rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution with id := rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.id ++ "Nondegenerate", conditions := [.int (.var "m"), .gt (.var "m") (.int (0))] ++ [.ne (.var "c") (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.Holds .real := by
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.body (rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.substs[0]!).2 (Section05_01_05.leftFactorOrOne rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env gs t source
  obtain ⟨m,hm,em⟩ : ∃ m : ℤ, 0 < m ∧ env "m"=(m:ℝ) := by
    have gi := gs (.int (.var "m")) (by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate])
    have gh := gs (.gt (.var "m") (.int 0)) (by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate])
    norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at gi gh
    obtain ⟨m,hm⟩ := gi
    have e := (intValue?_eq_some_iff _ _).1 hm
    exact ⟨m,by exact_mod_cast (show (0:ℝ)<(m:ℝ) by rwa [←e]),e⟩
  have hM := (intValue?_eq_some_iff _ m).2 em
  have plus : intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;rfl)
  have hc := gs _ (show (.ne (.var "c") (.int 0)) ∈ rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.conditions by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate])
  simp [Condition.Holds,Defined,eval,FieldInterpretation.real] at hc
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate,rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution,Defined,eval,FieldInterpretation.real,hn] at hs
  have bounds := mem_Ioo_of_eventually_mul hc (t:=t) (by
    filter_upwards [source] with z h
    norm_num [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate,rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution, Defined, eval, FieldInterpretation.real,hM,hn] at h
    tauto)
  have ht := source.self_of_nhds
  norm_num [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate,rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution,Defined,eval,FieldInterpretation.real,hM,hn] at ht
  have hz : (env "a"+env "b"*Real.arccos (env "c"*t))≠0 ∨ 0≤k := by
    by_cases nn:0≤k;exact Or.inr nn;left;exact (show k<0 → _ by tauto) (by omega)
  have trig := Real.cos_arccos bounds.1.le bounds.2.le
  have trig' := Real.sin_arccos (env "c"*t)
  have rad : 0 < 1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith : 0<1-env "c"*t) (by linarith : 0<1+env "c"*t)]
  have fac : env "c" * env "d" + env "e"*(env "c"*t) = env "c"*(env "d"+env "e"*t) := by ring
  have rootEq : 1+ -(env "c"^2*t^2) = 1-(env "c"*t)^2 := by ring
  have rn : Real.sqrt (1 - t^2*(env "c")^2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith only [rad])).ne'
  have scalePow : env "c"^(m+1)≠0 := zpow_ne_zero _ hc
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate,rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution,Section05_01_05.leftFactorOrOne,Defined,eval,IsDifferentiable,derivativeExpr,Expr.varList,FieldInterpretation.real,DerivativeLaws.real,hM,hn,plus,scalePow,trig,trig',fac,mul_zpow,rootEq]
  all_goals try grind
  all_goals rw [zpow_add_one₀ hc]
  all_goals field_simp [hc, (Real.sqrt_pos.mpr rad).ne']

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.5 #8: rewriting as another integral. -/
theorem rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.conditions
      rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.body rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.result
      rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.integrals rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.substs :=
        by
  intro env hcs t hF
  simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate, rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hfx : P.powDefined (c * d + e * (c * t)) m := by
    rw [show c * d + e * (c * t) = c * (d + e * t) by ring]
    exact K.defined_of_toInt?_of_ne_zero (mul_ne_zero (by tauto) hba0) hi1
  have hfx0 := K.ne_zero _ _ hfx
  have hfxw := al.ne_zero _ _ hfx
  have hfc : P.powDefined (c) m := K.defined_of_toInt?_of_ne_zero (by tauto) hi1
  have hfc0 := K.ne_zero _ _ hfc
  have hfcw := al.ne_zero _ _ hfc
  have hd1 : P.powDefined c (m + 1) := by
    have h := hfc
    exact K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬P.pow (c) (m + 1) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hti1 : I.sin (I.fn UnaryOperation.arccos (c * t)) = I.root (1 + (-(c * t) ^ 2)) 2 := by
    exact (iv.sin_arccos _ hbb.self_of_nhds).trans (congrArg (fun x => I.root x 2) (by ring))
  have hti2 : I.cos (I.fn UnaryOperation.arccos (c * t)) = c * t := by
    exact iv.cos_arccos _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arccos (c * t)), P.powDefined (a + b * x) n :=
    (((hasDerivAt_id' (I.fn UnaryOperation.arccos (c * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arccos (c * t)), P.powDefined (c * d + e * I.cos x) m :=
    (((hasDerivAt_fun_comp (f := fun x => x) (fc.cos _) (hasDerivAt_id' (I.fn UnaryOperation.arccos (c * t)))).const_mul
      _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (c * d + e * I.cos (I.fn UnaryOperation.arccos (c * t))) m
      rw [hti2]
      exact hfx))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => I.fn UnaryOperation.arccos (c * v)) h1
    (hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c * t) ^ 2)) hbb.self_of_nhds hbbs30
    (by ring)) ((hasDerivAt_id' t).const_mul _))).const_mul _).fun_neg).congr_deriv ?_
  simp only [hti1, hti2]
  have hal1 : P.pow (c * d + e * (c * t)) m = P.pow c m * P.pow (d + e * t) m := by
    rw [show c * d + e * (c * t) = c * (d + e * t) by ring] at hfx ⊢
    exact (al.mul_base _ _ _ (Or.inl (hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk)) hfx
      hba.self_of_nhds).2
  simp only [hal1]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hfc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hu1 hu2 hba hbb hbc hbbr3 hbbs3 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow c (m + 1) = W3 at *
  generalize P.pow c m = W4 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hz6 : c * d + e * (c * t) = z6 at *
  field_simp

theorem rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_real : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real InverseFunctionValueLaws.real
    TrigAndExpLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

theorem rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_off_all_cuts : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex TrigAndExpLaws.complex PowerAlgebraLaws.complex StrictOrderLaws.complex

theorem rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_complex : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.5 #13: rewriting as another integral. -/
theorem rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.conditions
      rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.body rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.result
      rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, ho2, hi3, ho3, -, -, -, -⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have hbcn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2)) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W2 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize P.pow (f + g * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real : rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .real :=
  rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_complex : rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution_holds_complex : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution, rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate]) (by simp)
    rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution_holds_real : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution, rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate]) (by simp)
    rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution_holds_real_integer_exponents : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution, rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate]) (by simp)
    rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_real_integer_exponents
