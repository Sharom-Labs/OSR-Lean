module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRules001To016
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:11"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.pow (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "A", "B", "C", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))))) (.int 0),
    .ne (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)]
  priority := 19326
  description := "RUBI 3.2.3 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:11" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#11"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.body (rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.integrals[0]!).2 (rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrSelf rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  rcases hn : intValue? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rn [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real,hn] at ht
  have g0 := hc _ (show rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.conditions[0]! ∈ rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.conditions by simp [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate])
  rn [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at g0
  have g1 := hc _ (show rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.conditions[1]! ∈ rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.conditions by simp [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate])
  rn [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at g1
  have g2 := hc _ (show rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.conditions[2]! ∈ rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.conditions by simp [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate])
  rn [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at g2
  let U := fun w:ℝ => env "d"+env "e"*w
  let V := fun w:ℝ => env "f"+env "g"*w
  let R := Real.sqrt (U t)
  let S := Real.sqrt (V t)
  have ht := hF.self_of_nhds
  rn [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, hn] at ht
  have rv : S≠0 := by tauto
  have arg : 0 < env "c"*R*S⁻¹ := by tauto
  have ru : R≠0 := by intro hh; simp [hh] at arg
  have up : 0<U t := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ru))
  have vp : 0<V t := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm rv))
  have R2 : R^2=U t := Real.sq_sqrt up.le
  have S2 : S^2=V t := Real.sq_sqrt vp.le
  have den : env "A"+env "B"*t+env "C"*t^2≠0 := by tauto
  have dg : HasDerivAt (fun w => Real.sqrt (U w)*(Real.sqrt (V w))⁻¹)
      (((env "e"/(2*R))*S-R*(env "g"/(2*S)))/S^2) t := by
    have dU := (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")).sqrt up.ne'
    have dV := (((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")).sqrt vp.ne'
    apply (dU.div dV rv).congr_deriv
    simp [R,S,U,V]
  have nearU : ∀ᶠ w in 𝓝 t, 0≤U w ∧ 0≤V w ∧ Real.sqrt (V w)≠0 := by
    filter_upwards [hF] with w hw
    rn [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real,hn] at hw
    tauto
  have cA : ContinuousAt (fun u:ℝ => env "c"*u) (R*S⁻¹) := continuousAt_const.mul continuousAt_id
  have harg : 0<env "c"*(R*S⁻¹) := by rwa [←mul_assoc]
  have nearLog : ∀ᶠ u in 𝓝 (R*S⁻¹), 0<env "c"*u :=
    cA.tendsto.eventually (lt_mem_nhds harg)
  have nearI := eventually_ne_nhds (mul_ne_zero ru (inv_ne_zero rv))
  have hlog : kn<0 → env "a"+env "b"*Real.log (env "c"*(R*S⁻¹))≠0 := by rw [←mul_assoc]; tauto
  have nearV : kn<0 → ∀ᶠ u in 𝓝 (R*S⁻¹), env "a"+env "b"*Real.log (env "c"*u)≠0 := fun h =>
    (continuousAt_const.add (continuousAt_const.mul ((Real.continuousAt_log harg.ne').comp cA))).eventually_ne (hlog h)
  rn [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real,leftFactorOrSelf,hn]
  refine ⟨g2,⟨nearU.mono (fun _ hw => hw.1),nearU.mono (fun _ hw => hw.2.1),nearU.mono (fun _ hw => hw.2.2)⟩,
    ⟨⟨nearLog,nearV⟩,nearI⟩,_,dg,?_⟩
  let T := env "A"+env "B"*t+env "C"*t^2
  let K := env "e"*env "f"+ -(env "d"*env "g")
  have knz : K≠0 := g2.2
  have tnz : T≠0 := den
  have eqD : R^2*S^2*env "C" = T*env "e"*env "g" := by
    rw [R2,S2]; dsimp [U,V,T]; linear_combination g0 - t*g1
  have diff : env "e"*S^2-env "g"*R^2=K := by rw [R2,S2]; dsimp [U,V,K]; ring
  have slp : ((env "e"/(2*R)*S-R*(env "g"/(2*S)))/S^2) = K/(2*R*S^3) := by
    rw [←diff]; field_simp [ru,rv]
  change (env "a"+env "b"*Real.log (env "c"*R*S⁻¹))^kn*T⁻¹ =
    2*env "e"*env "g"*(K⁻¹*(env "C")⁻¹)*((env "a"+env "b"*Real.log (env "c"*(R*S⁻¹)))^kn*(S*R⁻¹))*_
  rw [slp,←mul_assoc (env "c") R S⁻¹]
  generalize (env "a"+env "b"*Real.log (env "c"*R*S⁻¹))^kn=P
  field_simp [knz,tnz,ru,rv,g2.1]
  linear_combination P*eqD

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.2.3 #10: rewriting as the same integral. -/
theorem rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated.conditions
      rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated.body rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated.result
      rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r, env "s" = s, env "u" = u at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated_holds_real : rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated.HoldsForAllExponents .real :=
  rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated_holds_complex : rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
