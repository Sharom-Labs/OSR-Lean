module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
public import OSR.Toolkit.LogarithmProducts
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearSubstitution
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.sampleAssignment (s : String) : ℂ := if s="f" ∨ s="q" ∨ s="d" ∨ s="c" ∨ s="p" ∨ s="n" ∨ s="a" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ log(f x^q)^m (a + b log(c (d + e x^n)^p))/x, when q (m + 1) ≠ 0 and p ≠ 0 -/
def rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "q")))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "q")))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.app2 .mul (.var "q") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "q") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "q")))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p", "q"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "q") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9302
  description := "∫ log(f x^q)^m (a + b log(c (d + e x^n)^p))/x, when q (m + 1) ≠ 0 and p ≠ 0"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:27" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#27"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.sampleAssignment := by
    norm_num [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate, rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.sampleAssignment "x" w) rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate, rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate rfl rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate, rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.2
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate] at hi
    subst i
    rfl

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def Section03_04.cTimesEPowerPOverF : Expr := Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "c") (.pow (Toolkit.variableExpression "e") (Toolkit.variableExpression "p"))) (.pow (Toolkit.variableExpression "f") (.int (-1)))

/-- Principal-log equality using the existing complex vocabulary. Both arguments lie
on the negative ray precisely when the original ratio is strictly positive real. -/
def Section03_04.conditionIsPositiveReal (r : Expr) : Condition := .eq
  (Toolkit.sumExpression (.app1 .ln (Toolkit.productExpression (.int (-1)) r)) (.app1 .ln (Toolkit.productExpression (.int (-1)) (.pow r (.int (-1))))))
  (Toolkit.productExpression (.int 2) (.app1 .ln (.int (-1))))

def Section03_04.conditionsArgumentMatchesDerivative : List Condition := [Toolkit.conditionIsZero (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .ln cTimesEPowerPOverF))),Toolkit.conditionVariableIsZero "d",.eq (Toolkit.variableExpression "m") (.int (-2)),
  .eq (Toolkit.variableExpression "q") (Toolkit.productExpression (Toolkit.variableExpression "n") (Toolkit.variableExpression "p")), conditionIsPositiveReal cTimesEPowerPOverF]

end

section
open OSR OSR.Calculus Filter Topology

def rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateWithAddedConditions : CalculusRule :=
  Toolkit.ruleWithExtraConditions rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate "_cancelling_log_factors" (Toolkit.disjunctionsOfConditions Toolkit.conditionsZeroLogarithmFactorOfBinomial Section03_04.conditionsArgumentMatchesDerivative)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section03_04.log_neg_add_log_neg_inv_eq_iff_positive_real (r : ℂ) : Complex.log (-r) + Complex.log (-(r⁻¹)) = 2*Complex.log (-1) ↔
    ∃ y : ℝ, 0 < y ∧ r=y := by
  constructor
  · intro h
    have hi : (-r).arg + (-(r⁻¹)).arg = Real.pi + Real.pi := by
      simpa only [two_mul,Complex.add_im,Complex.log_im,Complex.arg_neg_one] using congrArg Complex.im h
    have eq : (-r).arg = Real.pi := by linarith [Complex.arg_le_pi (-r),Complex.arg_le_pi (-(r⁻¹))]
    obtain ⟨neg,real⟩ := Complex.arg_eq_pi_iff.mp eq
    refine ⟨r.re,by simpa using neg,?_⟩
    apply Complex.ext <;> simp_all
  · rintro ⟨y,hy,rfl⟩
    have logNeg (x : ℝ) (hx : 0 < x) : Complex.log (-(x:ℂ)) = (Real.log x:ℂ)+Complex.log (-1) := by
      simpa using (Complex.log_ofReal_mul (x := -1) hx (by norm_num))
    rw [← Complex.ofReal_inv,logNeg _ hy,logNeg _ (inv_pos.mpr hy),Real.log_inv,Complex.ofReal_neg]; ring

def Section03_04.logPowerLogBinomialOverXNondegenerateMatched := Toolkit.ruleWithExtraConditions rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate "_matched_log_terms" conditionsArgumentMatchesDerivative

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem Section03_04.logPowerLogBinomialOverXNondegenerateMatched_complex : logPowerLogBinomialOverXNondegenerateMatched.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" logPowerLogBinomialOverXNondegenerateMatched.conditions rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.body rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.result rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.integrals
  intro env gs t source
  have guard : Toolkit.AllConditionsHoldComplex env conditionsArgumentMatchesDerivative := Toolkit.extra_conditions_hold_of_restricted_rule gs
  have old : Toolkit.AllConditionsHoldComplex env rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm] at hh
  have cm := (intValue?_eq_some_iff _ _).1 hm
  rcases hq : intValue? (env "q") with _ | jq
  · have hh := source.self_of_nhds
    simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hq] at hh
  have cq := (intValue?_eq_some_iff _ _).1 hq
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hq,hn] at hh
  have cn := (intValue?_eq_some_iff _ _).1 hn
  rcases hp : intValue? (env "p") with _ | jp
  · have hh := source.self_of_nhds
    simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hq,hn,hp] at hh
  have cp := (intValue?_eq_some_iff _ _).1 hp
  have nextm : intValue? (env "m"+1) = some (jm+1) := (intValue?_eq_some_iff _ _).2 (by rw [cm]; push_cast; ring)
  have nextn : intValue? (env "n"+ -1) = some (jn-1) := (intValue?_eq_some_iff _ _).2 (by rw [cn]; push_cast; ring)
  have ng := old (.ne (.var "p") (.int 0)) (by simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate])
  simpl [Condition.Holds,Defined,eval] at ng
  have nn : jp ≠ 0 := by intro h; apply ng; rw [cp,h]; simp
  have denom (x : ℂ) (hx : Defined FieldInterpretation.complex (Function.update env "x" x) rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.body) : env "d" + env "e" * x ^ jn ≠ 0 := by
    intro zz
    simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hq,hn,hp,nextm,nextn,zz,zero_zpow jp nn] at hx
  have g1 := old _ (show rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.conditions[1]! ∈ rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.conditions by simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate])
  simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Condition.Holds,Defined,eval] at g1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hq,hn,hp,nextm,nextn,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hq,hn,hp,nextm,nextn,assignmentWithIntegralValues,dd,g1] at hv ⊢
    all_goals grind
  · have ga := guard _ (show (conditionsArgumentMatchesDerivative[0]!) ∈ conditionsArgumentMatchesDerivative by simp [conditionsArgumentMatchesDerivative])
    have gd := guard _ (show (conditionsArgumentMatchesDerivative[1]!) ∈ conditionsArgumentMatchesDerivative by simp [conditionsArgumentMatchesDerivative])
    have gm := guard _ (show (conditionsArgumentMatchesDerivative[2]!) ∈ conditionsArgumentMatchesDerivative by simp [conditionsArgumentMatchesDerivative])
    have gq := guard _ (show (conditionsArgumentMatchesDerivative[3]!) ∈ conditionsArgumentMatchesDerivative by simp [conditionsArgumentMatchesDerivative])
    have gf := guard _ (show (conditionsArgumentMatchesDerivative[4]!) ∈ conditionsArgumentMatchesDerivative by simp [conditionsArgumentMatchesDerivative])
    simpl [conditionsArgumentMatchesDerivative,Condition.Holds,Defined,eval,FieldInterpretation.complex,hp] at gd gm gq
    let ρ := env "c"*(env "e")^jp*(env "f")⁻¹
    have G : env "a"+env "b"*Complex.log ρ=0 := by
      simpl [conditionsArgumentMatchesDerivative,cTimesEPowerPOverF,Toolkit.conditionIsZero,Toolkit.sumExpression,Toolkit.productExpression,Toolkit.variableExpression,Condition.Holds,Defined,eval,FieldInterpretation.complex,hp,ρ] at ga ⊢
      tauto
    have positive : ∃ r : ℝ, 0 < r ∧ ρ=r := by
      apply (log_neg_add_log_neg_inv_eq_iff_positive_real ρ).mp
      simpl [conditionsArgumentMatchesDerivative,conditionIsPositiveReal,cTimesEPowerPOverF,Toolkit.conditionIsZero,Toolkit.sumExpression,Toolkit.productExpression,Toolkit.variableExpression,Condition.Holds,Defined,eval,FieldInterpretation.complex,hp,ρ] at gf ⊢
      tauto
    obtain ⟨r,rpos,hr⟩ := positive
    have nf : env "f" ≠ 0 := by intro hf; simp [ρ,hf] at hr; exact (show (r:ℂ) ≠ 0 by exact_mod_cast rpos.ne') hr.symm
    have jm0 : jm = -2 := by exact_mod_cast cm.symm.trans gm
    have jq0 : jq=jn*jp := by exact_mod_cast (show (jq:ℂ) = (jn:ℂ)*(jp:ℂ) by rw [←cq,←cn,←cp,gq])
    have args (w : ℂ) : env "c"*(env "d"+env "e"*w^jn)^jp = (r:ℂ)*(env "f"*w^jq) := by
      rw [← hr,gd,zero_add,mul_zpow,← zpow_mul,jq0]; dsimp [ρ]; field_simp [nf]
    have factors (w : ℂ) (nz : w ≠ 0) : env "a"+env "b"*Complex.log (env "c"*(env "d"+env "e"*w^jn)^jp) = env "b"*Complex.log (env "f"*w^jq) := by
      rw [args,Complex.log_ofReal_mul rpos (mul_ne_zero nf (zpow_ne_zero _ nz))]
      rw [hr,← Complex.ofReal_log rpos.le] at G
      linear_combination G
    let L (w : ℂ) := Complex.log (env "f"*w^jq)
    have nz (w : ℂ) (hw : Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.body) : w ≠ 0 ∧ L w ≠ 0 := by
      simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hq,hn,hp,jm0,L] at hw ⊢
      tauto
    obtain ⟨nt,nL⟩ := nz t source.self_of_nhds
    have ne : env "e" ≠ 0 := by have dd := denom t source.self_of_nhds; intro ze; simp [ze,gd] at dd
    have q0 : env "q" ≠ 0 := by tauto
    let K := env "b"*env "e"
    have Kp : -1*env "b"*env "e"*env "n"*env "p"*(env "q"*(env "m"+1))⁻¹ = K := by
      dsimp [K]; rw [gm]; norm_num; rw [gq] at q0 ⊢; field_simp [left_ne_zero_of_mul q0,right_ne_zero_of_mul q0]
    have h := slopes _ (show rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.integrals[0]! ∈ rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.integrals by simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate])
    have H : HasDerivAt (Φ "I1") (t^(jn-1)*(L t)⁻¹*(env "e"*t^jn)⁻¹) t := by
      simpa [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,eval,FieldInterpretation.complex,hq,hn,nextm,nextn,L,jm0,gd] using h
    let C := env "b"*(env "q"*(env "m"+1))⁻¹
    apply ((H.const_mul K).const_add C).congr_deriv _ |>.congr_of_eventuallyEq
    · filter_upwards [source] with w hw
      have n := (nz w hw).2
      change eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.integrals.map Prod.fst) Φ "x" w) rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.result = _
      simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,eval,FieldInterpretation.complex,hq,hn,hp,nextm,assignmentWithIntegralValues,jm0,factors w (nz w hw).1]
      change (L w)⁻¹*(env "b"*L w)*((env "m"+1)⁻¹*(env "q")⁻¹) + _ = _
      rw [show (L w)⁻¹*(env "b"*L w)=env "b" by field_simp]
      dsimp [C]; simp only [mul_inv_rev] at Kp ⊢
      linear_combination Φ "I1" w * Kp
    · simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,eval,FieldInterpretation.complex,hm,hq,hn,hp,factors t nt,jm0]
      change K*(t^(jn-1)*(L t)⁻¹*((t^jn)⁻¹*(env "e")⁻¹)) = ((L t)^2)⁻¹*(env "b"*L t)*t⁻¹
      rw [zpow_sub_one₀ nt]
      dsimp [K]; field_simp [nL,nt,ne,zpow_ne_zero _ nt]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def Section03_04.logPowerLogBinomialOverXNondegenerateRestricted := Toolkit.ruleWithExtraConditions rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate "_zero_log_factor" Toolkit.conditionsZeroLogarithmFactorOfBinomial

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem Section03_04.logPowerLogBinomialOverXNondegenerateRestricted_complex : logPowerLogBinomialOverXNondegenerateRestricted.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" logPowerLogBinomialOverXNondegenerateRestricted.conditions rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.body rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.result rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.integrals
  intro env gs t source
  have guard : Toolkit.AllConditionsHoldComplex env Toolkit.conditionsZeroLogarithmFactorOfBinomial := Toolkit.extra_conditions_hold_of_restricted_rule gs
  have old : Toolkit.AllConditionsHoldComplex env rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm] at hh
  have cm := (intValue?_eq_some_iff _ _).1 hm
  rcases hq : intValue? (env "q") with _ | jq
  · have hh := source.self_of_nhds
    simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hq] at hh
  have cq := (intValue?_eq_some_iff _ _).1 hq
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hq,hn] at hh
  have cn := (intValue?_eq_some_iff _ _).1 hn
  rcases hp : intValue? (env "p") with _ | jp
  · have hh := source.self_of_nhds
    simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hq,hn,hp] at hh
  have cp := (intValue?_eq_some_iff _ _).1 hp
  have nextm : intValue? (env "m"+1) = some (jm+1) := (intValue?_eq_some_iff _ _).2 (by rw [cm]; push_cast; ring)
  have nextn : intValue? (env "n"+ -1) = some (jn-1) := (intValue?_eq_some_iff _ _).2 (by rw [cn]; push_cast; ring)
  have ng := old (.ne (.var "p") (.int 0)) (by simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate])
  simpl [Condition.Holds,Defined,eval] at ng
  have nn : jp ≠ 0 := by intro h; apply ng; rw [cp,h]; simp
  have denom (x : ℂ) (hx : Defined FieldInterpretation.complex (Function.update env "x" x) rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.body) : env "d" + env "e" * x ^ jn ≠ 0 := by
    intro zz
    simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hq,hn,hp,nextm,nextn,zz,zero_zpow jp nn] at hx
  have g1 := old _ (show rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.conditions[1]! ∈ rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.conditions by simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate])
  simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Condition.Holds,Defined,eval] at g1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hq,hn,hp,nextm,nextn,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hq,hn,hp,nextm,nextn,assignmentWithIntegralValues,dd,g1] at hv ⊢
    all_goals grind
  · have choice := Toolkit.allConditionsHoldComplex_disjunctionsOfConditions_iff.mp guard
    simp only [Toolkit.AllConditionsHoldComplex,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at choice
    simpl [Toolkit.variableExpression,Toolkit.sumExpression,Toolkit.productExpression,Toolkit.conditionVariableIsZero,Toolkit.conditionIsZero,Toolkit.conditionLogarithmFactorIsZero,Condition.Holds,Defined,eval,hm,hq,hn,hp,nextm,nextn] at choice
    simpl [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate,eval,FieldInterpretation.complex,hm,hq,hn,hp,nextm,nextn,assignmentWithIntegralValues]
    rcases choice with h | h
    · rcases h with ⟨ha,hb⟩; simp [ha,hb,hasDerivAt_const]
    · obtain ⟨h0,h⟩ := h
      have zero : env "a"+env "b"*Complex.log (env "c"*(env "d"+env "e")^jp)=0 := by
        simpa [FieldInterpretation.complex,hp] using h.2
      rcases h0 with he|nj
      · simp [he] at zero
        simp [he,zero,hasDerivAt_const]
      · have j0 : jn=0 := by exact_mod_cast (cn.symm.trans nj)
        simp [j0,nj,zero,hasDerivAt_const]

end

section
open OSR OSR.Calculus Filter Topology

/-- `rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateCancellingLogCase`, stated through its shared definition. -/
def rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateCancellingLogCase : CalculusRule := { rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateWithAddedConditions with id := "integration.rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateCancellingLogCase" }

theorem rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateCancellingLogCase_holds_complex_integer_exponents : rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateCancellingLogCase.Holds .complex := by
  show rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateWithAddedConditions.Holds .complex
  intro env gs t source
  have h : Toolkit.AllConditionsHoldComplex env (Toolkit.disjunctionsOfConditions Toolkit.conditionsZeroLogarithmFactorOfBinomial Section03_04.conditionsArgumentMatchesDerivative) := Toolkit.extra_conditions_hold_of_restricted_rule gs
  have old : Toolkit.AllConditionsHoldComplex env rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases Toolkit.allConditionsHoldComplex_disjunctionsOfConditions_iff.mp h with h0|hm
  · apply Section03_04.logPowerLogBinomialOverXNondegenerateRestricted_complex env _ t source
    exact fun c hc => (List.mem_append.mp hc).elim (old c) (h0 c)
  · apply Section03_04.logPowerLogBinomialOverXNondegenerateMatched_complex env _ t source
    exact fun c hc => (List.mem_append.mp hc).elim (old c) (hm c)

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

theorem rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate_holds_real_integer_exponents : rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.conditions rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.body rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.result rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hi2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hA0 := hc (.ne (.app2 .mul (.var "q") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hp0 : env "p" ≠ 0 := by have h := hc (.ne (.var "p") (.int 0)) (by simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_q : intValue? (env "q") with _ | jq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_q, -Real.log_eq_zero] at h
  have h_q : env "q" = (jq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_n : intValue? (env "n") with _ | jn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_q, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (jn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | jp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_q, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (jp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have em1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have en1 : intValue? (env "n" + -1 * 1) = some (jn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_n]; push_cast; ring)
  have en1' : intValue? (env "n" + -1) = some (jn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_n]; push_cast; ring)
  have hjp0 : jp ≠ 0 := by intro h; apply hp0; rw [h_p, h]; simp
  have hEne : ∀ w : ℝ, 0 < env "c" * (env "d" + env "e" * w ^ jn) ^ jp → (env "d" + env "e" * w ^ jn) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow jp hjp0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.body →
      0 < env "f" * w ^ jq ∧ (k < 0 → Real.log (env "f" * w ^ jq) ≠ 0) ∧ 0 < env "c" * (env "d" + env "e" * w ^ jn) ^ jp ∧ w ≠ 0 := by
    intro w h
    simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_n, hk_p, em1, en1, en1', hm1, hi2, -Real.log_eq_zero] at h
    tauto
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_n, hk_p, em1, en1, en1', hm1, hi2, -Real.log_eq_zero, h1, h4, hEne w h3]
    first | done | exact fun h => h2 (by omega) | exact ⟨fun _ => h4, fun h => h2 (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_q, hk_n, hk_p, em1, en1, en1', hm1, hi2, -Real.log_eq_zero, h1, h3, h4, hA0]
    first | done | exact fun h => h2 (by omega) | exact ⟨fun h => h2 (by omega), fun _ => h4⟩ | exact ⟨fun h => h2 (by omega), fun _ => hEne w h3⟩
  · simp only [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hp1', hL0', hp2', ht0⟩ := hBody t hF.self_of_nhds
    have hE0 := hEne t hp2'
    have hL1 : Real.log (env "f" * t ^ jq) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (hL0' (by omega))
      · exact Or.inr (by omega)
    have hL0 : Real.log (env "f" * t ^ jq) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hL0' h)
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (jn - 1) * Real.log (env "f" * t ^ jq) ^ (k + 1) * (env "d" + env "e" * t ^ jn)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_q, hk_n, hk_p, em1, en1, en1', hm1, hi2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.body = Real.log (env "f" * t ^ jq) ^ k * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t ^ jn) ^ jp)) * t⁻¹ := by
      simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, hk_m, hk_q, hk_n, hk_p, em1, en1, en1', hm1, hi2, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.result) =
        fun w => (((Real.log (env "f" * w ^ jq) ^ (k + 1) * (env "a" + (env "b" * Real.log (env "c" * (env "d" + (env "e" * w ^ jn)) ^ jp)))) * (env "q" * (env "m" + 1))⁻¹) + (((((((-1) * env "b") * env "e") * env "n") * env "p") * (env "q" * (env "m" + 1))⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_q, hk_n, hk_p, em1, en1, en1', hm1, hi2, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hL1d := Toolkit.hasDerivAt_log_monomial (env "f") t jq hp1'
    have hEd : HasDerivAt (fun w => (env "d" + env "e" * w ^ jn)) (env "e" * ((jn : ℝ) * t ^ (jn - 1))) t :=
      ((hasDerivAt_zpow jn t (Or.inl ht0)).const_mul _).const_add _
    have hL2 := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t ^ jn) jp hp2').comp t hEd
    have hΛ := (hL2.const_mul (env "b")).const_add (env "a")
    have hL1p := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hL1) hL1d
    refine (((hL1p.mul hΛ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hL0, zpow_sub_one₀ ht0]
    generalize Real.log (env "f" * t ^ jq) ^ k = Lk
    generalize Real.log (env "f" * t ^ jq) = L1
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t ^ jn) ^ jp)) = Lm
    simp only [div_eq_mul_inv]
    generalize hEe : (env "d" + env "e" * t ^ jn) = E at hE0 ⊢
    simp only [h_m, h_q, h_n, h_p] at *
    try casesm* _ ∧ _
    field_simp
    push_cast
    ring

end

section
open OSR OSR.Calculus

/-- integration.rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateCancellingLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateCancellingLogCase_holds_real_integer_exponents : rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateCancellingLogCase.Holds .real := by
  show rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateWithAddedConditions.Holds .real
  show ReductionHolds FieldInterpretation.real "x" rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateWithAddedConditions.conditions rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateWithAddedConditions.body rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateWithAddedConditions.result rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerateWithAddedConditions.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.conditions rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.body rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.result rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate.integrals from rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:28"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n")))) (.var "p")))))) (.var "q"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "g") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))]
  substs := [("I1", (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .or (.eq (.var "q") (.int 1)) (.int (.var "n")),
    .ne (.var "g") (.int 0)]
  priority := 19002
  description := "RUBI 3.4 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:28" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#28"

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
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- RUBI 3.4 #28: `x ↦ f + g x`. -/
theorem rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.conditions rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.body rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.result rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.integrals
      rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.substs :=
  substitutionHolds_cPlusDTimesX (I := I) (rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.integrals.head!.2) (c := "f") (d := "g")
    (by decide) (by decide) (by decide) (fun env hcs => by
      simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "g") (.int 0)) (by simp [rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate]))

theorem rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.Holds .real := rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.Holds .complex := rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.4 #20: rewriting as the same integral. -/
theorem rubi03_04Rule028BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule028BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.conditions
      rubi03_04Rule028BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.body rubi03_04Rule028BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.result
      rubi03_04Rule028BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_04Rule028BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q, env "r" = r, env "s" = s at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_04Rule028BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_real : rubi03_04Rule028BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_04Rule028BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_04Rule028BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_complex : rubi03_04Rule028BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_04Rule028BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.4 #25: rewriting as the same integral. -/
theorem rubi03_04Rule035XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule035XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.conditions
      rubi03_04Rule035XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.body rubi03_04Rule035XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.result
      rubi03_04Rule035XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_04Rule035XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r, env
    "s" = s at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_04Rule035XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_real : rubi03_04Rule035XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_04Rule035XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_04Rule035XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_complex : rubi03_04Rule035XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_04Rule035XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.4 #29: rewriting as the same integral. -/
theorem rubi03_04Rule040PowerOfLinearInLogOfPowerOfBinomialInLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule040PowerOfLinearInLogOfPowerOfBinomialInLinearUnevaluated.conditions
      rubi03_04Rule040PowerOfLinearInLogOfPowerOfBinomialInLinearUnevaluated.body rubi03_04Rule040PowerOfLinearInLogOfPowerOfBinomialInLinearUnevaluated.result
      rubi03_04Rule040PowerOfLinearInLogOfPowerOfBinomialInLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_04Rule040PowerOfLinearInLogOfPowerOfBinomialInLinearUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_04Rule040PowerOfLinearInLogOfPowerOfBinomialInLinearUnevaluated_holds_real : rubi03_04Rule040PowerOfLinearInLogOfPowerOfBinomialInLinearUnevaluated.HoldsForAllExponents .real :=
  rubi03_04Rule040PowerOfLinearInLogOfPowerOfBinomialInLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_04Rule040PowerOfLinearInLogOfPowerOfBinomialInLinearUnevaluated_holds_complex : rubi03_04Rule040PowerOfLinearInLogOfPowerOfBinomialInLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_04Rule040PowerOfLinearInLogOfPowerOfBinomialInLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.4 #28: rewriting as another integral. -/
theorem rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.conditions
      rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.body rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.result
      rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.integrals rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (f + g * t), P.powDefined x n :=
    K.defined_nhds _ _ hba.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (f + g * t), P.powDefined (d + e * P.pow x n) p :=
    (((K.hasDerivAt_comp_div (f := fun x => x) hba.self_of_nhds
      (hasDerivAt_id' (f + g * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (f + g * t), I.lnDefined (c * P.pow (d + e * P.pow x n) p) :=
    ((K.hasDerivAt_comp_div (f := fun x => d + e * P.pow x n) hbb.self_of_nhds
      (((K.hasDerivAt_comp_div (f := fun x => x) hba.self_of_nhds
      (hasDerivAt_id' (f + g * t))).const_mul _).const_add _)).const_mul _).continuousAt.eventually
      (lc.nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (f + g * t), P.powDefined (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) q
    :=
    (((hasDerivAt_fun_comp (f := fun x => c * P.pow (d + e * P.pow x n) p) (lc.ln _ hbc.self_of_nhds)
      ((K.hasDerivAt_comp_div (f := fun x => d + e * P.pow x n) hbb.self_of_nhds
      (((K.hasDerivAt_comp_div (f := fun x => x) hba.self_of_nhds
      (hasDerivAt_id' (f + g * t))).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => f + g * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * P.pow (f + g * t) n) p)) q = W1 at *
  generalize I.ln (c * P.pow (d + e * P.pow (f + g * t) n) p) = ln1 at *
  generalize P.pow (d + e * P.pow (f + g * t) n) p = W2 at *
  generalize P.pow (f + g * t) n = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + e * W3 = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp

theorem rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_real : rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.x rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.conditions rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.body rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.result
      rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.integrals rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 14) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i :=
    2) rfl)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow_eq_pow_div_of_power_substitution K A hv (hc _
    (List.mem_of_getElem? (i := 1) rfl)) hn))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution)) (.var rfl) (by decide)))))) (.var rfl) (by decide))

theorem rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution .real :=
  rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitution_holds_complex_integer_exponents : rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitution, rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitution_holds_real : rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitution, rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitution_holds_real_integer_exponents : rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitution, rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_real_integer_exponents
