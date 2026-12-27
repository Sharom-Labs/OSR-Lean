module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_04_03.ProofsCubicRootOverLinearExpansions -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_04_03.ProofsNestedSquareRootSubstitution -- shake: keep (proof discovery)
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2)) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.var "a") (.int (-1))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.var "a")) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 19393
  description := "RUBI 1.3.3 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:23" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#23"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate.body (rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have g0 := hc _ (show rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[0]! ∈ rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate])
  rnorm [rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3] at g0
  have g1 := hc _ (show rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[1]! ∈ rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate])
  rnorm [rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3] at g1
  have g2 := hc _ (show rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[2]! ∈ rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate])
  rnorm [rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3] at g2
  have hPoint := hF.self_of_nhds
  rnorm [rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2,i3] at hPoint hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let M := c+d*t^2
  let S := Real.sqrt M
  let U := a*t+b*S
  let Q := a*t^2+b*t*S
  let H (u : ℝ) := 1+u^2*a⁻¹
  change a^2+ -(b^2*d)=0 at g0
  change b^2*c+a=0 at g1
  change a≠0 at g2
  have bn : b ≠ 0 := by intro hz; simp [hz,g2] at g1
  have sn : S ≠ 0 := hPoint.2.2.2
  have tn : t ≠ 0 := hPoint.2.2.1
  have sqS : S^2=M := Real.sq_sqrt hPoint.1.1
  have un : U ≠ 0 := by
    have idU : U*(a*t-b*S) = a := by
      dsimp only [U]
      change S^2 = c+d*t^2 at sqS
      clear * - g0 g1 sqS
      grobner
    intro hz
    simp [hz] at idU
    exact g2 idU.symm
  have factor : t*U = Q := by dsimp only [U,Q]; ring
  have qp : 0<Q := lt_of_le_of_ne hPoint.1.2 (by rw [← factor]; exact Ne.symm (mul_ne_zero tn un))
  have idH : H U = 2*Q := by
    dsimp only [H,U,Q]
    field_simp [g2]
    change S ^ 2 = c+d*t^2 at sqS
    clear * - g0 g1 sqS
    grobner
  have posH : 0<H U := by rw [idH]; positivity
  have nearH : ∀ᶠ u in 𝓝 U, 0<H u :=
    (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually (lt_mem_nhds posH)
  have mp : 0<M := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sn))
  have derivative : HasDerivAt (fun x : ℝ => c+d*x^2) (d*(2*t)) t := by
    simpa using (((hasDerivAt_pow 2 t).const_mul d).const_add c)
  have du := ((hasDerivAt_id' t).const_mul a).add ((derivative.sqrt mp.ne').const_mul b)
  have slope : a+b*(d*(2*t)/(2*S)) = a*U/(b*S) := by
    dsimp only [U]
    field_simp [bn,sn]
    clear * - g0
    grobner
  have hs : Real.sqrt (H U)=Real.sqrt 2 * Real.sqrt Q := by
    rw [idH,Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
  refine ⟨g2,hF.1.1,⟨⟨g2,nearH.mono fun _ hu => hu.le⟩,
    nearH.mono fun _ hu => (Real.sqrt_pos.mpr hu).ne'⟩, _, du, ?_⟩
  simp only [mul_one]
  change Real.sqrt Q*(S⁻¹*t⁻¹) = Real.sqrt 2*b*a⁻¹*(Real.sqrt (H U))⁻¹*(a+b*(d*(2*t)/(2*S)))
  rw [slope,hs]
  have sqQ := Real.sq_sqrt qp.le
  field_simp [g2,bn,sn,tn,(Real.sqrt_pos.mpr qp).ne',show Real.sqrt 2≠0 by positivity]
  clear * - sqQ factor
  grobner

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03_holds_real_integer_exponents : rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03.conditions rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03.body rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03.result rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03.integrals
  intro env hc t hF
  have i0 : intValue? (0 : ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1 : ℝ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i4 : intValue? (4 : ℝ) = some 4 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hd : ∀ w : ℝ, env "e" * w * (env "a" * w + env "b" * √(env "c" + env "d" * w ^ 2)) =
      env "a" * env "e" * w ^ 2 + env "b" * env "e" * w * √(env "c" + env "d" * w ^ 2) := fun w => by ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03, Defined, eval, FieldInterpretation.real, i0, i1, i2, i3, i4, im1, im2] at hw ⊢
    first | (simp only [hd] at hw; tauto)
  · exact Eventually.of_forall fun w => by simp [rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    simp [rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03, eval, assignmentWithIntegralValues, FieldInterpretation.real, i0, i1, i2, i3, i4, im1, im2] at hΦ ⊢
    first | (simp only [hd]; exact hΦ) | (rw [hd]; exact hΦ)

end

section
open Calculus

/-- RUBI 1.4.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 29 (OSR legacy ID). -/
def rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm : CalculusRule := { rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03 with
  id := "integration.rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm"
  legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:29"
  priority := 102595
  description := "RUBI 1.4.3, source rule 29 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:29"
    "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#29" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.conditions ++
    [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

/-- RUBI 1.4.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 31 (OSR legacy ID). -/
def rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewriting : CalculusRule := { rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03 with
  id := "integration.rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewriting"
  legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:31"
  priority := 102597
  description := "RUBI 1.4.3, source rule 31 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:31"
    "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#31" "61e9c18ea248061cd83c67882f7c91a73cef912d" }

theorem rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_real_integer_exponents : rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewriting.Holds .real :=
  rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03_holds_real_integer_exponents

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_real_integer_exponents : rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution, rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate]) (by simp)
    rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = c = d = e = 1`, at `x = 1`. -/
theorem rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03.heads rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03 .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env _ t hF => ?_
  simp only [rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03, assignmentWithIntegrals, AllIntegrandsDefined] at hF ⊢
  read_rule at hF ⊢
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (env "c" + env "d" * t ^ 2) 2 = S at *
  have he : env "e" * t * (env "a" * t + env "b" * S) = env "a" * env "e" * t ^ 2 + env "b" * env "e" * t * S := by ring
  rw [← he]
  exact ⟨hF, rfl⟩

theorem rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03.heads rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03 .complex := .of_off_all_cuts (by decide) rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03_holds_off_all_cuts

end

end OSR.Rubi
