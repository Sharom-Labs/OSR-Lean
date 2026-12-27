module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyInteger

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate : CalculusRule := {rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution with id := rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.id ++ "Nondegenerate", conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")), .int (.var "m"), .gt (.var "d") (.int (0)), .or (.gt (.var "m") (.int (0))) (.int (.var "n")), .or (.gt (.var "m") (.int (0))) (.gt (.var "n") (.int (0)))] ++ [.ne (.var "c") (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  change SubstitutionHolds FieldInterpretation.real "x" rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.body rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.result rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.integrals rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.substs
  intro env gs t source
  have gE := gs _ (show rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[0]! ∈ rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at gE
  have gM := gs _ (show rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[1]! ∈ rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at gM
  have gD := gs _ (show rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[2]! ∈ rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at gD
  have hc := gs _ (show rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[5]! ∈ rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at hc
  obtain ⟨m,hm⟩ := gM
  have em := (intValue?_eq_some_iff _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;rfl)
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hn] at hs
  have hs := source.self_of_nhds
  norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hm,hn] at hs
  have dp : 0 < 1+(env "c"*t)^2 := by positivity
  have rootNZ := (Real.sqrt_pos.mpr dp).ne'
  have rootD := (Real.sqrt_pos.mpr gD).ne'
  have scaleNZ := zpow_ne_zero (m+1) hc
  have inverse : Real.sinh (Real.arsinh (env "c"*t)) = env "c"*t := Real.sinh_arsinh _
  have factor : env "c"*env "f"+env "g"*(env "c"*t) = env "c"*(env "f"+env "g"*t) := by ring
  have b1 := Toolkit.eventually_ne_zero_of_neg_exponent (f:=fun u:ℝ => env "a"+env "b"*u) (y:=Real.arsinh (env "c"*t)) k (by fun_prop) (by dsimp;tauto)
  have b2 := Toolkit.eventually_ne_zero_of_neg_exponent (f:=fun u:ℝ => env "c"*env "f"+env "g"*Real.sinh u) (y:=Real.arsinh (env "c"*t)) m (by fun_prop) (by
    dsimp; rw [inverse,factor]; intro neg;exact mul_ne_zero hc (by tauto))
  have roots : Real.sqrt (env "d"+env "e"*t^2) = Real.sqrt (env "d") * Real.sqrt (1+(env "c"*t)^2) := by
    rw [← Real.sqrt_mul gD.le]
    congr 1
    have e : env "e"=((env "c")^2*env "d") := by linarith
    rw [e];ring
  have line := (hasDerivAt_id' t).const_mul (env "c")
  have curve := (Real.hasDerivAt_arsinh _).comp t line
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hm,hn] at hz ⊢
    · change ∀ᶠ u in 𝓝 (Real.arsinh (env "c"*t)), _
      filter_upwards [b1,b2] with z hz hy
      norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hm,hn]
      exact ⟨hz,hy⟩
  · filter_upwards with z
    norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,assignmentWithSubstitutedIntegralValues,hm,m1,gD.le,rootD,scaleNZ,hc]
  · have slope := slopes _ (show rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.integrals[0]! ∈ rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.integrals by simp [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution])
    norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,assignmentWithSubstitutedIntegralValues,substitutedValueAt,hm,hn,m1] at slope ⊢
    have derivative := (slope.comp t curve).const_mul (((Real.sqrt (env "d"))⁻¹*(env "c"^(m+1))⁻¹))
    apply derivative.congr_deriv
    simp only [Function.comp_apply,inverse,factor,mul_zpow,roots,zpow_add_one₀ hc]
    field_simp [hc,rootD,rootNZ]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.5 #18: rewriting as another integral. -/
theorem rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rm : RootOfProductLaws I P) (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
      (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions
      rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.body rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.result
      rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.integrals rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate, rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, -, -, hn1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hbb (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne_zero_of_root_ne_zero hbd.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hfx : P.powDefined (c * f + g * (c * t)) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring]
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
  have hg2 : ¬I.root (d) 2 = 0 := by exact (rm.root_pos d (by tauto)).2
  have hrd := rm.root_pos d (by tauto)
  have hti1 : I.fn UnaryOperation.sinh (I.fn UnaryOperation.arcsinh (c * t)) = c * t := by
    exact iv.sinh_arcsinh _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arcsinh (c * t)), P.powDefined (a + b * x) n :=
    (((hasDerivAt_id' (I.fn UnaryOperation.arcsinh (c * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arcsinh (c * t)), I.fnDefined UnaryOperation.sinh x :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hu3 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arcsinh (c * t)), P.powDefined (c * f + g * I.fn UnaryOperation.sinh x) m :=
    (((hasDerivAt_fun_comp (f := fun x => x) (fc.sinh _) (hasDerivAt_id' (I.fn UnaryOperation.arcsinh (c * t)))).const_mul
      _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (c * f + g * I.fn UnaryOperation.sinh (I.fn UnaryOperation.arcsinh (c * t))) m
      rw [hti1]
      exact hfx))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => I.fn UnaryOperation.arcsinh (c * v)) h1
    (hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + (c * t) ^ 2) hbb.self_of_nhds (by ring))
    ((hasDerivAt_id' t).const_mul _))).const_mul _).congr_deriv ?_
  simp only [hti1]
  have hal1 : P.pow (c * f + g * (c * t)) m = P.pow c m * P.pow (f + g * t) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring] at hfx ⊢
    exact (al.mul_base _ _ _ (Or.inl (hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk)) hfx
      hba.self_of_nhds).2
  simp only [hal1]
  have hal2 : I.root (d + c ^ 2 * d * t ^ 2) 2 = I.root d 2 * I.root (1 + (c * t) ^ 2) 2 := by
    rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + (c * t) ^ 2) by ring]
    exact rm.root _ _ (by tauto) hbbr5.self_of_nhds
  simp only [hal2]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hfc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hu1 hu2 hu3 hba hbb hbc hbd hbe hbbr5 hbbs5 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W1 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z3 at *
  generalize P.pow (f + g * t) m = W2 at *
  generalize P.pow c (m + 1) = W3 at *
  generalize I.root d 2 = z4 at *
  generalize P.pow c m = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz3 : a + b * z3 = z3 at *
  generalize hz8 : c * f + g * (c * t) = z8 at *
  field_simp

theorem rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_real : rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootOfProductLaws.real
    InverseFunctionValueLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

end

end OSR.Rubi
