module

public import OSR.SymbolicDerivative.ComplexLaws
public import OSR.Toolkit.HyperbolicDoubleAngle
public import OSR.Toolkit.SampleValues
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.Semantics
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.IntegralValues
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.Soundness
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! # Weights with powers and logarithms of hyperbolic functions, and corrected rules -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus








abbrev negativeIfElseSelf (neg : Bool) (x : Expr) := if neg then productExpression integerNegativeOne x else x


abbrev cTimesXPowerN := productExpression (variableExpression "c") xPowerN

abbrev signedBTimesD (neg : Bool) := productExpression (negativeIfElseSelf neg (variableExpression "b")) (variableExpression "d")

abbrev xPowerOfSignedBTimesDTimesN (neg : Bool) := powerExpression (variableExpression "x") (productExpression (signedBTimesD neg) (variableExpression "n"))

abbrev dTimesAPlusBTimesLogarithm := productExpression (variableExpression "d") (sumExpression (variableExpression "a") (productExpression (variableExpression "b") (logarithmExpression cTimesXPowerN)))

abbrev powerQOfHTimesLogarithmTerm := powerExpression (productExpression (variableExpression "h") (sumExpression (variableExpression "e") (productExpression (variableExpression "f") (logarithmExpression (productExpression (variableExpression "g") (powerExpression (variableExpression "x") (variableExpression "m"))))))) (variableExpression "q")

abbrev logarithmPowerTimesHyperbolicOfLogarithm (sh : Bool) := productExpression powerQOfHTimesLogarithmTerm (.app1 (if sh then .sinh else .cosh) dTimesAPlusBTimesLogarithm)

abbrev xPowerTimesLogarithmPower (neg : Bool) := productExpression (xPowerOfSignedBTimesDTimesN neg) powerQOfHTimesLogarithmTerm

abbrev hyperbolicOfLogarithmExpansionCoefficient (sh neg : Bool) := productExpression
  (productExpression (negativeIfElseSelf (sh && neg) (exponentialExpression (productExpression (negativeIfElseSelf neg (variableExpression "a")) (variableExpression "d")))) (powerExpression cTimesXPowerN (signedBTimesD neg)))
  (powerExpression (productExpression (.int 2) (xPowerOfSignedBTimesDTimesN neg)) integerNegativeOne)

abbrev hyperbolicOfLogarithmExpansionResult (sh : Bool) := sumExpression (productExpression (hyperbolicOfLogarithmExpansionCoefficient sh true) (variableExpression "I1")) (productExpression (hyperbolicOfLogarithmExpansionCoefficient sh false) (variableExpression "I2"))

abbrev hyperbolicOfLogarithmExpansionIntegrands : List (String × Expr) := [("I1",xPowerTimesLogarithmPower true),("I2",xPowerTimesLogarithmPower false)]

def logarithmPowerTimesHyperbolicOfLogarithmRule (sh : Bool) : CalculusRule :=
  let file := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m"
  let rev := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
  let n := if sh then "27" else "28"
  {id := "integration.release4173_6_7_8_r"++n, legacyId := some ("rubi@"++rev++":"++file++":"++n),
   x := "x",shape := .antiderivRec,body := logarithmPowerTimesHyperbolicOfLogarithm sh,result := hyperbolicOfLogarithmExpansionResult sh,integrals := hyperbolicOfLogarithmExpansionIntegrands,
   independent := ["a","b","c","d","e","f","g","h","m","n","q"],conditions := [],
   priority := if sh then 6154 else 6155,
   description := "Split a weighted hyperbolic function of a logarithm into two exponential integrals.",
   provenance := {method := .derived,sources := [{name := "Rubi",revision := some rev,locator := file++"#"++n,license := some "MIT"}]} }

abbrev conditionBTimesDIsInteger := Condition.int (signedBTimesD false)

def logarithmPowerTimesHyperbolicOfLogarithmRuleNondegenerate (sh : Bool) : CalculusRule := {logarithmPowerTimesHyperbolicOfLogarithmRule sh with id := (logarithmPowerTimesHyperbolicOfLogarithmRule sh).id++"_nondegenerate",conditions := [conditionBTimesDIsInteger]}

def logarithmPowerTimesSinhOfLogarithmRule := logarithmPowerTimesHyperbolicOfLogarithmRule true

def logarithmPowerTimesCoshOfLogarithmRule := logarithmPowerTimesHyperbolicOfLogarithmRule false

def logarithmPowerTimesSinhOfLogarithmRuleNondegenerate := logarithmPowerTimesHyperbolicOfLogarithmRuleNondegenerate true

def logarithmPowerTimesCoshOfLogarithmRuleNondegenerate := logarithmPowerTimesHyperbolicOfLogarithmRuleNondegenerate false

end

section
open OSR OSR.Calculus
variable {K : Type} [NontriviallyNormedField K]

abbrev negatedIfValue (negative : Bool) (x : K) := if negative then -x else x

def hyperbolicOfLogarithmExpansionCoefficientValue (I : FieldInterpretation K) (sh neg : Bool) (a c d : K) (k : ℤ) :=
  negatedIfValue (sh && neg) (I.exp (negatedIfValue neg a*d)) * c^(if neg then -k else k) / 2

/-- All x-dependent powers in a released coefficient cancel on the source
domain. This includes x=0 when the inner exponent is zero. -/
theorem hyperbolic_of_logarithm_expansion_factor_value [CharZero K] (I : FieldInterpretation K) (sh neg : Bool) (E : String → K) (k n : ℤ)
    (hk : I.toInt? (E "b"*E "d")=some k) (hn : I.toInt? (E "n")=some n)
    (hyn : Defined I E cTimesXPowerN) (hy0 : eval I E cTimesXPowerN≠0) :
    Defined I E (xPowerOfSignedBTimesDTimesN neg) ∧ Defined I E (hyperbolicOfLogarithmExpansionCoefficient sh neg) ∧
    eval I E (xPowerOfSignedBTimesDTimesN neg) = (E "x"^n)^(if neg then -k else k) ∧
    eval I E (hyperbolicOfLogarithmExpansionCoefficient sh neg) = hyperbolicOfLogarithmExpansionCoefficientValue I sh neg (E "a") (E "c") (E "d") k := by
  let j := if neg then -k else k
  have he : eval I E (signedBTimesD neg)=(j:K) := by
    have e := (I.toInt?_eq ..).1 hk
    cases neg <;> simp [j,negativeIfElseSelf,eval,e]
  have hi := (I.toInt?_eq ..).1 hn
  have hj : I.toInt? (eval I E (signedBTimesD neg))=some j := (I.toInt?_eq ..).2 he
  have hm : I.toInt? (eval I E (productExpression (signedBTimesD neg) (variableExpression "n")))=some (n*j) := (I.toInt?_eq ..).2 (by
    change eval I E (signedBTimesD neg)*E "n"=_
    rw [he,hi,Int.cast_mul,mul_comm])
  have hm1 : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have hy : E "c"*E "x"^n ≠ 0 := by simpa [eval,hn] using hy0
  have xx := right_ne_zero_of_mul hy
  have u : (E "x")^(n*j)=(E "x"^n)^j := zpow_mul _ _ _
  have uj : E "x"^(n*j) ≠ 0 := u ▸ zpow_ne_zero _ xx
  have nz : n*j<0 → E "x"≠0 := by
    intro h hz
    apply uj
    rw [hz,zero_zpow _ h.ne]
  have zdom : Defined I E (xPowerOfSignedBTimesDTimesN neg) := by
    exact ⟨trivial,by cases neg <;> simp [negativeIfElseSelf,Defined],n*j,hm,nz⟩
  have ze : eval I E (xPowerOfSignedBTimesDTimesN neg)= (E "x"^n)^j := by
    calc
      _ = E "x"^(n*j) := eval_pow_of_toInt?_eq_some hm
      _ = _ := u
  have yd : Defined I E (powerExpression cTimesXPowerN (signedBTimesD neg)) :=
    ⟨hyn,by cases neg <;> simp [negativeIfElseSelf,Defined],j,hj,fun _ => hy0⟩
  have den : eval I E (productExpression (.int 2) (xPowerOfSignedBTimesDTimesN neg))≠0 := by
    change ((2:ℤ):K)*eval I E (xPowerOfSignedBTimesDTimesN neg)≠0
    rw [ze];exact mul_ne_zero (by norm_num) (zpow_ne_zero _ xx)
  have clean : Defined I E (hyperbolicOfLogarithmExpansionCoefficient sh neg) := by
    refine ⟨⟨?_,yd⟩,⟨⟨trivial,zdom⟩,trivial,-1,?_,fun _ => den⟩⟩
    · cases neg <;> cases sh <;> simp [negativeIfElseSelf,Defined]
    · simpa [eval] using hm1
  refine ⟨zdom,clean,ze,?_⟩
  have a : eval I E (negativeIfElseSelf (sh && neg) (exponentialExpression (productExpression (negativeIfElseSelf neg (variableExpression "a")) (variableExpression "d")))) =
      negatedIfValue (sh && neg) (I.exp (negatedIfValue neg (E "a")*E "d")) := by
    cases neg <;> cases sh <;> simp [negativeIfElseSelf,eval,negatedIfValue]
  have ey : eval I E cTimesXPowerN=E "c"*E "x"^n := by simp [eval,hn]
  change eval I E (negativeIfElseSelf (sh && neg) _) * eval I E (powerExpression cTimesXPowerN (signedBTimesD neg)) *
    eval I E (powerExpression (productExpression (.int 2) (xPowerOfSignedBTimesDTimesN neg)) integerNegativeOne) = _
  rw [a,eval_pow_of_toInt?_eq_some hj,ey]
  have le : I.toInt? (eval I E integerNegativeOne)=some (-1) := by simpa [eval] using hm1
  rw [eval_pow_of_toInt?_eq_some le]
  change _ * _ * (((2:ℤ):K)*eval I E (xPowerOfSignedBTimesDTimesN neg))^(-1:ℤ) = _
  rw [ze,mul_zpow]
  simp only [Int.cast_ofNat,zpow_neg_one, hyperbolicOfLogarithmExpansionCoefficientValue]
  change _ * (_ * (E "x"^n)^j) * (2*(E "x"^n)^j)⁻¹ = _ * _ / 2
  field_simp [zpow_ne_zero j xx]
  rfl

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem exponent_integer_necessary_for_hyperbolic_expansion (I : FieldInterpretation K) (sh : Bool) (env : String → K) (t : K) (Φ : String → K → K)
    (out : Defined I (assignmentWithIntegralValues env ["I1","I2"] Φ "x" t) (hyperbolicOfLogarithmExpansionResult sh)) : conditionBTimesDIsInteger.Holds I env := by
  obtain ⟨_,_,k,hk,_⟩ := out.2.1.1.2
  exact ⟨by simp [Defined,negativeIfElseSelf],k,by simpa [eval,assignmentWithIntegralValues,negativeIfElseSelf] using hk⟩

def sampleWithGivenBAndMNZero (b : K) (s : String) : K :=
  if s="b" then b else if s="m" ∨ s="n" then 0 else 1

theorem hyperbolic_expansion_integrand_defined_near_one (I : FieldInterpretation K) (ok : I.lnDefined 1 ∧ I.ln 1=0)
    (fn : ∀ sh : Bool, I.fnDefined (if sh then .sinh else .cosh) 1) (sh : Bool) (b : K) :
    ∀ᶠ z in 𝓝 (1:K), Defined I (Function.update (sampleWithGivenBAndMNZero b) "x" z) (_root_.OSR.Toolkit.logarithmPowerTimesHyperbolicOfLogarithm sh) := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  filter_upwards with z
  have hfn := fn sh
  cases sh <;> simp_all [Defined,eval,sampleWithGivenBAndMNZero]

theorem real_hyperbolic_defined_at_one (s : Bool) : FieldInterpretation.real.fnDefined (if s then .sinh else .cosh) 1 := by cases s <;> trivial

theorem complex_hyperbolic_defined_at_one (s : Bool) : FieldInterpretation.complex.fnDefined (if s then .sinh else .cosh) 1 := by cases s <;> trivial

end

section
open OSR OSR.Calculus Filter Topology

def _root_.OSR.Rubi.rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansionCopy : CalculusRule where
  id := "integration.rubi06_07_09Rule012LinearPowerTimesCothPowerOverLinearInCoshExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 6193
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def _root_.OSR.Rubi.rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionCopy : CalculusRule where
  id := "integration.rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m:14"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 6195
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#14", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def _root_.OSR.Rubi.rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansionCopy : CalculusRule where
  id := "integration.rubi06_07_09Rule020LinearPowerTimesSechPowerOverLinearInCoshExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m:20"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 6201
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#20", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

def HyperbolicOfLogarithmExpansion (I : FieldInterpretation K) (sh : Bool) :=
  ∀ (a b d y : K) (k : ℤ), b*d=(k:K) → I.lnDefined y →
    I.fn (if sh then .sinh else .cosh) (d*(a+b*I.ln y)) =
      negatedIfValue sh (I.exp (-a*d))*y^(-k)/2 + I.exp (a*d)*y^k/2

structure HyperbolicOfLogarithmExpansionHoldsAt (I : FieldInterpretation K) (sh : Bool) (E : String → K) (k : ℤ) : Prop where
  rd : ∀ neg, Defined I E (xPowerTimesLogarithmPower neg)
  cd : ∀ neg, Defined I E (hyperbolicOfLogarithmExpansionCoefficient sh neg)
  cv : ∀ neg, eval I E (hyperbolicOfLogarithmExpansionCoefficient sh neg)=hyperbolicOfLogarithmExpansionCoefficientValue I sh neg (E "a") (E "c") (E "d") k
  value : eval I E (logarithmPowerTimesHyperbolicOfLogarithm sh)=
    hyperbolicOfLogarithmExpansionCoefficientValue I sh true (E "a") (E "c") (E "d") k * eval I E (xPowerTimesLogarithmPower true) +
    hyperbolicOfLogarithmExpansionCoefficientValue I sh false (E "a") (E "c") (E "d") k * eval I E (xPowerTimesLogarithmPower false)

theorem hyperbolicOfLogarithmExpansionHoldsAt_of_integrand_defined [CharZero K] (I : FieldInterpretation K) (sh : Bool) (law : HyperbolicOfLogarithmExpansion I sh) (lognz : ∀ y, I.lnDefined y → y≠0)
    (E : String → K) (k : ℤ) (hk : I.toInt? (E "b"*E "d")=some k) (src : Defined I E (logarithmPowerTimesHyperbolicOfLogarithm sh)) :
    HyperbolicOfLogarithmExpansionHoldsAt I sh E k := by
  have lng : Defined I E (logarithmExpression cTimesXPowerN) := by cases sh <;> exact src.2.1.2.2.2
  obtain ⟨_,_,n,hn,_⟩ := lng.1.2
  change I.toInt? (E "n")=some n at hn
  have factors := fun neg => hyperbolic_of_logarithm_expansion_factor_value I sh neg E k n hk hn lng.1 (lognz _ lng.2)
  refine ⟨fun neg => ⟨(factors neg).1,src.1⟩,fun neg => (factors neg).2.1,
    fun neg => (factors neg).2.2.2,?_⟩
  have f := law (E "a") (E "b") (E "d") (eval I E cTimesXPowerN) k ((I.toInt?_eq ..).1 hk) lng.2
  have yy : eval I E cTimesXPowerN = E "c"*E "x"^n := by simp [eval,hn]
  have lt : eval I E (xPowerOfSignedBTimesDTimesN true)=(E "x"^n)^(-k) := (factors true).2.2.1
  have rt : eval I E (xPowerOfSignedBTimesDTimesN false)=(E "x"^n)^k := (factors false).2.2.1
  change eval I E powerQOfHTimesLogarithmTerm * eval I E (.app1 _ dTimesAPlusBTimesLogarithm) =
    _ * (eval I E (xPowerOfSignedBTimesDTimesN true)* eval I E powerQOfHTimesLogarithmTerm) + _ * (eval I E (xPowerOfSignedBTimesDTimesN false)*eval I E powerQOfHTimesLogarithmTerm)
  have vf : eval I E (.app1 (if sh then .sinh else .cosh) dTimesAPlusBTimesLogarithm) =
      I.fn (if sh then .sinh else .cosh) (E "d"*(E "a"+E "b"*I.ln (eval I E cTimesXPowerN))) := by cases sh <;> rfl
  rw [vf,f,yy,lt,rt,mul_zpow,mul_zpow]
  cases sh <;> simp [hyperbolicOfLogarithmExpansionCoefficientValue,negatedIfValue] <;> ring

theorem hyperbolic_of_logarithm_expansion_holds [CharZero K] (I : FieldInterpretation K) (sh : Bool) (law : HyperbolicOfLogarithmExpansion I sh) (lognz : ∀ y, I.lnDefined y → y≠0) :
    ReductionHolds I "x" [conditionBTimesDIsInteger] (logarithmPowerTimesHyperbolicOfLogarithm sh) (hyperbolicOfLogarithmExpansionResult sh) hyperbolicOfLogarithmExpansionIntegrands := by
  intro env gs t src
  have g := gs conditionBTimesDIsInteger (by simp)
  obtain ⟨_,k,hk⟩ := g
  let E (z : K) := Function.update env "x" z
  have pk (z : K) (hp : Defined I (E z) (logarithmPowerTimesHyperbolicOfLogarithm sh)) := hyperbolicOfLogarithmExpansionHoldsAt_of_integrand_defined I sh law lognz (E z) k
    (by simpa [E,eval,negativeIfElseSelf] using hk) hp
  refine ⟨?_,fun Φ slopes => ?_⟩
  · intro j hj
    simp only [hyperbolicOfLogarithmExpansionIntegrands,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [src] with z h
    · exact (pk z h).rd true
    · exact (pk z h).rd false
  let L (n : Bool) := hyperbolicOfLogarithmExpansionCoefficientValue I sh n (env "a") (env "c") (env "d") k
  let G (z : K) := assignmentWithIntegralValues env ["I1","I2"] Φ "x" z
  have compare (z : K) (hz : Defined I (E z) (logarithmPowerTimesHyperbolicOfLogarithm sh)) :
      Defined I (G z) (hyperbolicOfLogarithmExpansionResult sh) ∧ eval I (G z) (hyperbolicOfLogarithmExpansionResult sh)=L true*Φ "I1" z+L false*Φ "I2" z := by
    have same : Defined I (G z) (logarithmPowerTimesHyperbolicOfLogarithm sh) := by cases sh <;> exact hz
    have facts := hyperbolicOfLogarithmExpansionHoldsAt_of_integrand_defined I sh law lognz (G z) k (by simpa [G,assignmentWithIntegralValues,eval,negativeIfElseSelf] using hk) same
    have cf (neg : Bool) : eval I (G z) (hyperbolicOfLogarithmExpansionCoefficient sh neg)=L neg := facts.cv neg
    exact ⟨⟨⟨facts.cd true,trivial⟩,⟨facts.cd false,trivial⟩⟩,by
      change eval I (G z) (hyperbolicOfLogarithmExpansionCoefficient sh true)*Φ "I1" z+eval I (G z) (hyperbolicOfLogarithmExpansionCoefficient sh false)*Φ "I2" z=_
      rw [cf,cf]⟩
  have near := src.mono fun z hz => compare z hz
  refine ⟨near.mono (fun _ h => h.1),?_⟩
  have h₁ := slopes ("I1",xPowerTimesLogarithmPower true) (by simp [hyperbolicOfLogarithmExpansionIntegrands])
  have h₂ := slopes ("I2",xPowerTimesLogarithmPower false) (by simp [hyperbolicOfLogarithmExpansionIntegrands])
  have der := (h₁.const_mul (L true)).add (h₂.const_mul (L false))
  rw [(pk t src.self_of_nhds).value]
  exact der.congr_of_eventuallyEq (near.mono fun _ h => h.2)

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

/-- A recurrence can use a direct analytic derivative of its explicit term. -/
theorem reduction_holds_real_of_direct_hasDerivAt {cs : List Condition} (F E H K : Expr)
    (hEI : "I1" ∉ E.varList) (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (check : ∀ env : String → ℝ, (∀ k ∈ cs, k.Holds FieldInterpretation.real env) → ∀ t : ℝ,
      (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" v) F) →
      Defined FieldInterpretation.real env K ∧
      (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" v) H ∧
        Defined FieldInterpretation.real (Function.update env "x" v) E) ∧
      ∃ e', HasDerivAt (fun v => eval FieldInterpretation.real (Function.update env "x" v) E) e' t ∧
        eval FieldInterpretation.real (Function.update env "x" t) F = e' +
          eval FieldInterpretation.real env K * eval FieldInterpretation.real (Function.update env "x" t) H) :
    ReductionHolds FieldInterpretation.real "x" cs F (.app2 .add E (.app2 .mul K (.var "I1"))) [("I1", H)] := by
  intro env hcs t hF
  obtain ⟨hK, dom, e', dE, heq⟩ := check env hcs t hF
  have hfree : ∀ h ∈ ["I1"], h ∉ K.varList := by simpa using hKI
  have hdH := dom.mono fun _ z => z.1
  have hdE := dom.mono fun _ z => z.2
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact hdH
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards [hdE] with v hv
      simp only [List.map_cons, List.map_nil, Defined, (eval_assignmentWithIntegralValues_of_not_mem_single_integral hEI env Φ v).2,
        (eval_assignmentWithIntegralValues_const hKx hfree env Φ v).2, hK, hv, true_and]
    · have hf : (fun v => eval FieldInterpretation.real (assignmentWithIntegralValues env (([("I1", H)] : List (String × Expr)).map (·.1))
          Φ "x" v) (.app2 .add E (.app2 .mul K (.var "I1")))) =
          fun v => eval FieldInterpretation.real (Function.update env "x" v) E + eval FieldInterpretation.real env K * Φ "I1" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_assignmentWithIntegralValues_of_not_mem_single_integral hEI env Φ v).1,
          (eval_assignmentWithIntegralValues_const hKx hfree env Φ v).1]
        simp [assignmentWithIntegralValues]
      rw [hf, heq]
      exact dE.add (hΦ.const_mul _)

/-- Integer powers require a nonzero base only for negative exponents. -/
theorem hasDerivAt_real_zpow_comp {f : ℝ → ℝ} {x u : ℝ} (hf : HasDerivAt f u x) (k : ℤ)
    (hk : f x ≠ 0 ∨ 0 ≤ k) :
    HasDerivAt (fun t => f t ^ k) (((k:ℝ) * (f x)^(k-1))*u) x :=
  (hasDerivAt_zpow k (f x) hk).comp x hf

theorem hasDerivAt_real_sech (a : ℝ) :
    HasDerivAt (FieldInterpretation.real.fn .sech) (-(FieldInterpretation.real.fn .sech a) * FieldInterpretation.real.fn .tanh a) a := by
  have h := (DerivativeLaws.real.sech a (by trivial)).hasDerivAt
  refine h.congr_deriv ?_
  change -(Real.sinh a / Real.cosh a ^ (2:ℤ)) = -(RealFunctions.sech a)*Real.tanh a
  simp only [RealFunctions.sech, Real.tanh_eq_sinh_div_cosh, zpow_ofNat]
  field_simp [(Real.cosh_pos a).ne']

theorem hasDerivAt_real_csch {a : ℝ} (ha : Real.sinh a ≠ 0) :
    HasDerivAt (FieldInterpretation.real.fn .csch) (-(FieldInterpretation.real.fn .csch a) * FieldInterpretation.real.fn .coth a) a := by
  have h := (DerivativeLaws.real.csch a ha).hasDerivAt
  refine h.congr_deriv ?_
  change -(Real.cosh a / Real.sinh a ^ (2:ℤ)) = -(RealFunctions.csch a)*RealFunctions.coth a
  simp only [RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, zpow_ofNat]
  field_simp [(Real.cosh_pos a).ne', ha]

theorem hasDerivAt_real_tanh (a : ℝ) :
    HasDerivAt (FieldInterpretation.real.fn .tanh) ((FieldInterpretation.real.fn .sech a)^2) a := by
  have h := (DerivativeLaws.real.tanh a (by trivial)).hasDerivAt
  refine h.congr_deriv ?_
  change 1 / Real.cosh a ^ (2:ℤ) = (RealFunctions.sech a)^2
  simp [RealFunctions.sech]

theorem hasDerivAt_real_coth {a : ℝ} (h : Real.sinh a ≠ 0) :
    HasDerivAt (FieldInterpretation.real.fn .coth) (-((FieldInterpretation.real.fn .csch a)^2)) a := by
  refine (RealDerivatives.hasStrictDerivAt_coth h).hasDerivAt.congr_deriv ?_
  change -1 / (Real.sinh a)^2 = -(RealFunctions.csch a)^2
  simp [RealFunctions.csch, div_eq_mul_inv]

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def _root_.OSR.Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy : CalculusRule where
  id := "integration.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9829
  description := "RUBI 6.7.8 #13"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:13" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#13"

/-- integration.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def _root_.OSR.Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy : CalculusRule where
  id := "integration.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9830
  description := "RUBI 6.7.8 #14"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:14" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#14"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

noncomputable def hyperbolicCosineOfPiIPlusSquare (w : ℂ) := Complex.cosh ((Real.pi:ℂ)*Complex.I + w^2)

end

section
open OSR OSR.Calculus OSR.Toolkit

abbrev hyperbolicSineExpression := Expr.app1 .sinh

abbrev hyperbolicCosineExpression := Expr.app1 .cosh

abbrev uTimesSinhVPowerPTimesCoshWPowerP := productExpression (productExpression (variableExpression "u") (powerExpression (hyperbolicSineExpression (variableExpression "v")) (variableExpression "p"))) (powerExpression (hyperbolicCosineExpression (variableExpression "w")) (variableExpression "p"))

abbrev uTimesPowerOfSinhOfDoubleAngle := productExpression (variableExpression "u") (powerExpression (hyperbolicSineExpression (productExpression (.int 2) (variableExpression "v"))) (variableExpression "p"))

def derivedRuleFromRubiFile (n : Nat) (F H R : Expr) (vars : List String) (cs : List Condition) : CalculusRule :=
  let file := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m"
  let rev := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
  { id := "integration.release4173_6_7_9_r" ++ toString n
    legacyId := some ("rubi@" ++ rev ++ ":" ++ file ++ ":" ++ toString n)
    x := "x", shape := .antiderivRec, body := F, result := R
    integrals := [("I1",H)], independent := vars, conditions := cs, priority := 6181+n
    description := "Reduce products of hyperbolic functions with equal arguments."
    provenance := {method := .derived, sources := [{name := "Rubi", revision := some rev, locator := file ++ "#" ++ toString n, license := some "MIT"}]} }

def ruleProductOfSinhPowersToDoubleAngle := derivedRuleFromRubiFile 55 (uTimesProductOfHyperbolicPowers hyperbolicSineExpression) (uTimesPowerOfHyperbolicOfDoubleAngle hyperbolicSineExpression) (variableExpression "I1") ["p","q","u","v","w"] [conditionWEqualsV]

def ruleProductOfCoshPowersToDoubleAngle := derivedRuleFromRubiFile 56 (uTimesProductOfHyperbolicPowers hyperbolicCosineExpression) (uTimesPowerOfHyperbolicOfDoubleAngle hyperbolicCosineExpression) (variableExpression "I1") ["p","q","u","v","w"] [conditionWEqualsV]

def ruleSinhTimesCoshPowersToSinhDoubleAngle := derivedRuleFromRubiFile 61 uTimesSinhVPowerPTimesCoshWPowerP uTimesPowerOfSinhOfDoubleAngle (productExpression reciprocalOfTwoPowerP (variableExpression "I1")) ["p","u","v","w"] [conditionWEqualsV,.int (variableExpression "p")]

/-- Reciprocal integer powers cancel before any principal-power branch issue arises. -/
theorem inv_zpow_mul_add_div_zpow_of_opposite {K : Type*} [Field K] (a b y z : K) (m n : ℤ)
    (hy : y≠0) (sum : m+n=0) (defined : n<0 → a+b*(z/y)≠0) :
    (n<0 → a*y+b*z≠0) ∧ (y⁻¹)^m*(a+b*(z/y))^n=(a*y+b*z)^n := by
  have term : a*y+b*z=(a+b*(z/y))*y := by field_simp
  have inn : m = -n := by omega
  rw [term,inn,mul_zpow,zpow_neg,inv_zpow,inv_inv,mul_comm ((a+b*(z/y))^n)]
  exact ⟨fun h => mul_ne_zero (defined h) hy,rfl⟩

theorem integer_exponents_opposite_of_sum_zero (m n : ℝ) (i j : ℤ) (hm : intValue? m=some i) (hn : intValue? n=some j)
    (e : m+n=0) : i+j=0 := by
  rw [(intValue?_eq_some_iff ..).1 hm,(intValue?_eq_some_iff ..).1 hn] at e
  exact_mod_cast e

end

section
open OSR OSR.Calculus Filter Topology

abbrev RuleAppliesAtZeroWithNonzeroIntegrand {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K) (r : CalculusRule) :=
  ∃ env : String → K, (∀ c∈r.conditions,c.Holds I env) ∧
    (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) r.body) ∧ eval I env r.body≠0

def sampleWithNNegativeAndBZero (s : String) : ℝ := if s="n" then -1 else if s="b" then 0 else 1

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

def sampleWithEqualABAndGivenN (a n : K) (s : String) : K :=
  if s="a" ∨ s="b" then a else if s="n" then n else 1

end

section
open OSR OSR.Calculus

theorem exp_mul_add_mul_log_eq_zpow_complex (a b d y : ℂ) (k : ℤ) (e : b*d=(k:ℂ)) (nz : y≠0) :
    Complex.exp (d*(a+b*Complex.log y))=Complex.exp (a*d)*y^k := by
  calc
    _ = Complex.exp (a*d+(k:ℂ)*Complex.log y) := by rw [←e];congr 1;ring
    _ = _ := by rw [Complex.exp_add,Complex.exp_int_mul,Complex.exp_log nz]

theorem exp_mul_add_mul_log_eq_zpow_real (a b d y : ℝ) (k : ℤ) (e : b*d=(k:ℝ)) (nz : 0<y) :
    Real.exp (d*(a+b*Real.log y))=Real.exp (a*d)*y^k := by
  calc
    _ = Real.exp (a*d+ (k:ℝ)*Real.log y) := by rw [←e];congr 1;ring
    _ = _ := by rw [Real.exp_add,real_exp_intCast_mul,Real.exp_log nz]

def ruleWithConditionFNonzero (r:CalculusRule) : CalculusRule := {r with id:=r.id++"Nondegenerate",conditions:=r.conditions++[conditionFIsNonzero]}





abbrev functionOfV (op : UnaryOperation) := Expr.app1 op (variableExpression "v")

abbrev aTimesFirstPlusBTimesSecondHyperbolic (f g : UnaryOperation) := sumExpression (productExpression (variableExpression "a") (functionOfV f)) (productExpression (variableExpression "b") (functionOfV g))

abbrev hyperbolicPowerOverPowerOfCombination (f g : UnaryOperation) := productExpression (powerExpression (functionOfV f) (variableExpression "m")) (powerExpression (sumExpression (variableExpression "a") (productExpression (variableExpression "b") (functionOfV g))) (variableExpression "n"))

abbrev conditionsOppositeIntegerExponents : List Condition :=
  [.int (productExpression (sumExpression (variableExpression "m") (productExpression (.int (-1)) (.int 1))) (powerExpression (.int 2) (.int (-1)))),
   .eq (sumExpression (variableExpression "m") (variableExpression "n")) (.int 0)]

def ruleSechPowerOverPowerOfCombination := derivedRuleFromRubiFile 84 (hyperbolicPowerOverPowerOfCombination .sech .tanh) (powerExpression (aTimesFirstPlusBTimesSecondHyperbolic .cosh .sinh) (variableExpression "n"))
  (variableExpression "I1") ["a","b","m","n","v"] conditionsOppositeIntegerExponents

def ruleCschPowerOverPowerOfCombination := derivedRuleFromRubiFile 85 (hyperbolicPowerOverPowerOfCombination .csch .coth)
  (powerExpression (sumExpression (productExpression (variableExpression "b") (functionOfV .cosh)) (productExpression (variableExpression "a") (functionOfV .sinh))) (variableExpression "n"))
  (variableExpression "I1") ["a","b","m","n","v"] conditionsOppositeIntegerExponents

abbrev uTimesPowerNOfATimesExponential := productExpression (variableExpression "u") (powerExpression (productExpression (variableExpression "a") (.app1 .exp (productExpression (productExpression (variableExpression "a") (powerExpression (variableExpression "b") (.int (-1)))) (variableExpression "v")))) (variableExpression "n"))

abbrev conditionASquaredEqualsBSquared := Condition.eq (sumExpression (powerExpression (variableExpression "a") (.int 2)) (productExpression (.int (-1)) (powerExpression (variableExpression "b") (.int 2)))) (.int 0)

def ruleCoshSinhCombinationPowerToExponential := derivedRuleFromRubiFile 92 (productExpression (variableExpression "u") (powerExpression (aTimesFirstPlusBTimesSecondHyperbolic .cosh .sinh) (variableExpression "n")))
  uTimesPowerNOfATimesExponential (variableExpression "I1") ["a","b","n","u","v"] [conditionASquaredEqualsBSquared]

def expReduceWithConditionBNonzero := {ruleCoshSinhCombinationPowerToExponential with id:="integration.expReduceWithConditionBNonzero",conditions:=ruleCoshSinhCombinationPowerToExponential.conditions++[Condition.ne (variableExpression "b") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem cosh_sinh_combination_eq_exp_of_sq_eq (sh ch exp : K → K) (plus : ∀ t, ch t+sh t=exp t)
    (minus : ∀ t, ch t-sh t=exp (-t)) (a b t : K) (sq : a^2=b^2) (hb : b≠0) :
    a*ch t+b*sh t=a*exp (a*b⁻¹*t) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h <;> subst a
  · rw [mul_inv_cancel₀ hb,one_mul,←plus];ring
  · rw [show -b*b⁻¹=(-1:K) by rw [neg_mul,mul_inv_cancel₀ hb],neg_one_mul,←minus];ring

theorem b_ne_zero_necessary_for_exponential_rewriting (I : FieldInterpretation K) (env : String → K) (x : K)
    (h : Defined I (Function.update env "x" x) uTimesPowerNOfATimesExponential) : env "b"≠0 := by
  obtain ⟨_,_,j,hj,hneg⟩ := h.2.1.2.1.2
  have ie : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  simp [eval,ie] at hj
  subst j
  simpa [eval] using hneg (by decide)

end

section
open OSR OSR.Calculus Filter Topology

theorem slope_zero_of_eventually_integer {a b c t : ℂ}
    (h : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (c * (a + b * w)) = some k) : c * b = 0 := by
  by_contra hcb
  have path : ContinuousAt (fun s : ℝ => t + (s : ℂ) * (Complex.I / (c*b))) 0 := by
    fun_prop
  have hp : ∀ᶠ s : ℝ in 𝓝 0, ∃ k : ℤ,
      intValue? (c * (a + b * (t + (s : ℂ) * (Complex.I / (c*b))))) = some k :=
    (show Tendsto _ _ (𝓝 t) by simpa using path.tendsto).eventually h
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨k, hk⟩ := hb (y := ε/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε/2)]; linarith)
  obtain ⟨j, hj⟩ := h.self_of_nhds
  rw [intValue?_eq_some_iff] at hk hj
  have heq : c*(a+b*(t+((ε/2 : ℝ) : ℂ)*(Complex.I/(c*b)))) =
      c*(a+b*t)+((ε/2 : ℝ) : ℂ)*Complex.I := by
    have hc : c ≠ 0 := by intro h; simp [h] at hcb
    have hb0 : b ≠ 0 := by intro h; simp [h] at hcb
    field_simp [hc, hb0]
    ring
  rw [heq, hj] at hk
  have hh := congrArg Complex.im hk
  simp at hh
  linarith

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

/-- The argument already occurring in all three RUBI formulae. -/
def logArg : Expr := .app2 .mul (.var "c") (.pow (.var "x") (.var "n"))

/-- A local statement about the original complex rule at a point of its analytic branch. -/
def ComplexRuleHoldsOnAnalyticBranch (R : CalculusRule) : Prop :=
  ∀ env : String → ℂ, (∀ g ∈ R.conditions, g.Holds FieldInterpretation.complex env) → ∀ t : ℂ,
    eval FieldInterpretation.complex (Function.update env "x" t) logArg ∈ Complex.slitPlane →
    (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" v) R.body) →
    (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" v) R.result) ∧
    HasDerivAt (fun v => eval FieldInterpretation.complex (Function.update env "x" v) R.result)
      (eval FieldInterpretation.complex (Function.update env "x" t) R.body) t

theorem complexRuleHoldsOnAnalyticBranch_of_derivativeExpr (R : CalculusRule)
    (h : ∀ env : String → ℂ, (∀ g ∈ R.conditions, g.Holds FieldInterpretation.complex env) → ∀ t : ℂ,
      eval FieldInterpretation.complex (Function.update env "x" t) logArg ∈ Complex.slitPlane →
      (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" v) R.body) →
      IsDifferentiable DerivativeLaws.complex "x" (Function.update env "x" t) R.result ∧
      Defined FieldInterpretation.complex (Function.update env "x" t) R.result ∧
      eval FieldInterpretation.complex (Function.update env "x" t) R.body =
        eval FieldInterpretation.complex (Function.update env "x" t) (derivativeExpr "x" R.result)) : ComplexRuleHoldsOnAnalyticBranch R := by
  intro env hc t hcut hF
  obtain ⟨ok, defined, value⟩ := h env hc t hcut hF
  refine ⟨eventually_defined DerivativeLaws.complex "x" env t R.result ok defined, ?_⟩
  rw [value]
  exact (hasStrictDerivAt_eval DerivativeLaws.complex "x" env t R.result ok).hasDerivAt

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem _root_.OSR.Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy_integrand_on_log_branch : ComplexRuleHoldsOnAnalyticBranch Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy := by
  refine complexRuleHoldsOnAnalyticBranch_of_derivativeExpr _ ?_
  intro env hc t hcut hF
  rcases hm : FieldInterpretation.complex.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, hm] at h
  have em := (FieldInterpretation.complex.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, hn] at h
  have en := (FieldInterpretation.complex.toInt?_eq _ _).mp hn
  have intN3 : FieldInterpretation.complex.toInt? (-3:ℂ) = some (-3) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.complex.toInt? (-2:ℂ) = some (-2) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.complex.toInt? (-1:ℂ) = some (-1) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.complex.toInt? (0:ℂ) = some (0) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.complex.toInt? (1:ℂ) = some (1) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.complex.toInt? (2:ℂ) = some (2) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.complex.toInt? (3:ℂ) = some (3) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.complex.toInt? (4:ℂ) = some (4) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.complex.toInt? ((env "m" + (1))) = some (m + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : FieldInterpretation.complex.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : FieldInterpretation.complex.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g0
  have g1 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g1
  have hd := hF.self_of_nhds
  trigSimp [Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at hd
  have dm : m<0 → ((env "e"*t))≠0 := by trigSimp [ne_eq, mul_eq_zero] at hd ⊢; tauto
  have dt : n<0 → t ≠ 0 := by clear * - hd; tauto
  have logPos : env "c"*t^n ∈ Complex.slitPlane := by trigSimp [logArg, eval, hn] at hcut; exact hcut
  have negm0 : m<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm0 : ((env "e"*t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (negm0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm0 posm0
  have negm1 : (m + 1)<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm1 : ((env "e"*t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (negm1 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm1 posm1
  have negn0 : n<0 → (t)≠0 := by intro h; apply dt; omega
  have posn0 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (negn0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negn0 posn0
  have hclog := (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero logPos)).1
  have hnlog := (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero logPos)).2
  have hlnOk : DerivativeLaws.complex.lnOk (env "c"*t^n) := logPos
  have src0 : m<0 → ((env "e" * t)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S5 : (m + 1)<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "e" * t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have sinhDef (x : ℂ) : FieldInterpretation.complex.fnDefined .sinh x := trivial
  have coshDef (x : ℂ) : FieldInterpretation.complex.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigSimp [Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef, derivativeExpr]
    have sM : (env "e"*t)^(m+1) = (env "e"*t)^m*(env "e"*t) := by
      apply zpow_succ_eq_zpow_mul_self
      by_cases h : m<0; exact Or.inl (dm h); exact Or.inr (by omega)
    simp only [sM]
    have weight := cast_succ_mul_zpow_succ t (n-1)
    rw [show n-1+1=n by omega, ← en] at weight
    generalize (env "e"*t)^m = M
    generalize t^(n-1) = N0 at weight ⊢
    generalize t^n = N at hnlog logPos weight ⊢
    field_simp
    grobner

set_option maxHeartbeats 1600000 in
theorem _root_.OSR.Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy_integrand_on_log_branch : ComplexRuleHoldsOnAnalyticBranch Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy := by
  refine complexRuleHoldsOnAnalyticBranch_of_derivativeExpr _ ?_
  intro env hc t hcut hF
  rcases hm : FieldInterpretation.complex.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, hm] at h
  have em := (FieldInterpretation.complex.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, hn] at h
  have en := (FieldInterpretation.complex.toInt?_eq _ _).mp hn
  have intN3 : FieldInterpretation.complex.toInt? (-3:ℂ) = some (-3) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.complex.toInt? (-2:ℂ) = some (-2) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.complex.toInt? (-1:ℂ) = some (-1) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.complex.toInt? (0:ℂ) = some (0) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.complex.toInt? (1:ℂ) = some (1) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.complex.toInt? (2:ℂ) = some (2) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.complex.toInt? (3:ℂ) = some (3) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.complex.toInt? (4:ℂ) = some (4) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.complex.toInt? ((env "m" + (1))) = some (m + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : FieldInterpretation.complex.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : FieldInterpretation.complex.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g0
  have g1 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g1
  have hd := hF.self_of_nhds
  trigSimp [Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at hd
  have dm : m<0 → ((env "e"*t))≠0 := by trigSimp [ne_eq, mul_eq_zero] at hd ⊢; tauto
  have dt : n<0 → t ≠ 0 := by clear * - hd; tauto
  have logPos : env "c"*t^n ∈ Complex.slitPlane := by trigSimp [logArg, eval, hn] at hcut; exact hcut
  have negm0 : m<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm0 : ((env "e"*t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (negm0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm0 posm0
  have negm1 : (m + 1)<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm1 : ((env "e"*t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (negm1 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm1 posm1
  have negn0 : n<0 → (t)≠0 := by intro h; apply dt; omega
  have posn0 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (negn0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negn0 posn0
  have hclog := (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero logPos)).1
  have hnlog := (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero logPos)).2
  have hlnOk : DerivativeLaws.complex.lnOk (env "c"*t^n) := logPos
  have src0 : m<0 → ((env "e" * t)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S5 : (m + 1)<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "e" * t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have sinhDef (x : ℂ) : FieldInterpretation.complex.fnDefined .sinh x := trivial
  have coshDef (x : ℂ) : FieldInterpretation.complex.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigSimp [Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef, derivativeExpr]
    have sM : (env "e"*t)^(m+1) = (env "e"*t)^m*(env "e"*t) := by
      apply zpow_succ_eq_zpow_mul_self
      by_cases h : m<0; exact Or.inl (dm h); exact Or.inr (by omega)
    simp only [sM]
    have weight := cast_succ_mul_zpow_succ t (n-1)
    rw [show n-1+1=n by omega, ← en] at weight
    generalize (env "e"*t)^m = M
    generalize t^(n-1) = N0 at weight ⊢
    generalize t^n = N at hnlog logPos weight ⊢
    field_simp
    grobner

end

end OSR.Toolkit
