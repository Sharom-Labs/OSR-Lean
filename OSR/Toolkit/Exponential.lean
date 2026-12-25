module

public import OSR.FractionalPower.Semantics
public import OSR.Toolkit.Statements
import OSR.Toolkit.General
public import OSR.Toolkit.ExpressionAbbreviations

@[expose] public section
noncomputable section

/-! # Exponentials of linear and quadratic functions, and nested powers -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def sampleWithFTwoAndBZero (s : String) : K := if s="F" then 2 else if s="b" then 0 else 1

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- A function with derivatives near `t` that is integer-valued near `t` has zero
derivative near `t`. -/
theorem eventually_deriv_eq_zero_of_eventually_int (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) {g g' : 𝕜 → 𝕜} {t : 𝕜}
    (hd : ∀ᶠ w in 𝓝 t, HasDerivAt g (g' w) w) (hI : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, g w = n) :
    ∀ᶠ w in 𝓝 t, g' w = 0 := by
  filter_upwards [hd, hI.eventually_nhds] with w hdw hIw
  exact deriv_eq_zero_of_eventually_eq hdw (eventually_eq_of_eventually_int_of_norm hint hdw.continuousAt hIw)

theorem exists_ne_of_eventually {p : 𝕜 → Prop} {t : 𝕜} (h : ∀ᶠ w in 𝓝 t, p w) :
    ∃ w, w ≠ t ∧ p w := by
  obtain ⟨w, hw, hw'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {t}ᶜ ∈ 𝓝[≠] t)).exists
  exact ⟨w, hw', hw⟩

end

section
open OSR OSR.Calculus OSR.Toolkit

abbrev conditionATimesVIsInteger := Condition.int aTimesV

abbrev conditionATimesBTimesLogarithmIsInteger := Condition.int aTimesBTimesLogarithmOfF

end

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K]

theorem exponential_split_conditions_necessary (I : FieldInterpretation K) (env : String → K) (t : K)
    (dom : Defined I (Function.update env "x" t) uTimesExponentialTimesPowerOfZ) :
    conditionATimesVIsInteger.Holds I env ∧ conditionATimesBTimesLogarithmIsInteger.Holds I env := by
  obtain ⟨⟨_,_,h1,n,hn,_⟩,_,h2,m,hm,_⟩ := dom
  exact ⟨by simpa [Condition.Holds,Defined,eval] using
           (show ∃ k, I.toInt? (env "a"*env "v")=some k from ⟨n,by simpa [eval] using hn⟩),
         ⟨by simpa [Defined,eval] using h2, ⟨m,by simpa [eval] using hm⟩⟩⟩

theorem complex_cpow_add_mul_log (f z a b v : ℂ) (hf : f≠0) (hz : z≠0) :
    f^(a*(v+b*Complex.log z))=f^(a*v)*z^(a*b*Complex.log f) := by
  simp only [Complex.cpow_def_of_ne_zero hf,Complex.cpow_def_of_ne_zero hz,← Complex.exp_add]
  congr 1
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The derivative of `F^(g v)`. -/
theorem hasDerivAt_const_base_pow_comp {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F L g' t : 𝕜} {g : 𝕜 → 𝕜}
    (h : ∀ p, P.powDefined F p ∧ HasDerivAt (fun q => P.pow F q) (P.pow F p * L) p)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun v => P.pow F (g v)) (P.pow F (g t) * L * g') t :=
  (h (g t)).2.comp t hg

theorem hasDerivAt_linear_sq (c d t : 𝕜) :
    HasDerivAt (fun v => (c + d * v) ^ 2) (2 * (c + d * t) * d) t :=
  ((hasDerivAt_const_add_mul_variable c d t).pow 2).congr_deriv (by norm_num)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- `a + b v + c v^2` is not constant near a point unless `c = 0`. -/
theorem leading_coefficient_eq_zero_of_eventually_const {a b c t s : 𝕜}
    (h : ∀ᶠ v in 𝓝 t, a + b * v + c * v ^ 2 = s) : c = 0 := by
  have h1 : ∀ᶠ v in 𝓝 t, b + 2 * c * v = 0 := h.eventually_nhds.mono fun v hv =>
    ((((hasDerivAt_const_add_mul_variable a b v).add ((hasDerivAt_pow 2 v).const_mul c)).congr_deriv
      (by norm_num; ring)).unique ((hasDerivAt_const v s).congr_of_eventuallyEq hv))
  have h2 := (hasDerivAt_const_add_mul_variable b (2 * c) t).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq
    h1)
  simpa using h2

end

section
open OSR OSR.Calculus Filter Topology

abbrev nestedPowerVariableExpression (s : String) : Expr := .var s



abbrev nestedPowerExpression (a b : Expr) : Expr := .pow a b

abbrev reciprocalOfPower (a : Expr) : Expr := nestedPowerExpression a (.int (-1))

abbrev powerOfNestedExponential : Expr := nestedPowerExpression (nestedPowerExpression (nestedPowerVariableExpression "F") (productExpression (nestedPowerVariableExpression "c")
  (sumExpression (nestedPowerVariableExpression "a") (productExpression (nestedPowerVariableExpression "b") (nestedPowerVariableExpression "x"))))) (nestedPowerVariableExpression "n")

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def sampleWithGivenFZV (f z v : K) (s : String) : K :=
  if s="F" then f else if s="z" then z else if s="v" then v else 1

theorem not_exists_toInt_half (I : FieldInterpretation K) : ¬ ∃ n : ℤ, I.toInt? (1/2:K)=some n := by
  rintro ⟨n,hn⟩
  have eq := (I.toInt?_eq ..).1 hn
  have doubled : (1:K)=((2*n:ℤ):K) := by push_cast;linear_combination 2*eq
  have bad : (1:ℤ)=2*n := by exact_mod_cast doubled
  omega

/-- Each missing guard has its own nonzero defined Statements.lp49ExpSplit_input. The other guard
continues to hold in each counterexample. -/
theorem exists_samples_violating_exponential_split_conditions (I : FieldInterpretation K) (E : K) (h1 : I.lnDefined 1 ∧ I.ln 1=0)
    (he : I.lnDefined E ∧ I.ln E=1/2) :
    (∃ env : String → K, conditionATimesVIsInteger.Holds I env ∧ ¬ conditionATimesBTimesLogarithmIsInteger.Holds I env ∧
        (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) uTimesExponentialOfAVPlusLogarithmTerm) ∧ eval I env uTimesExponentialOfAVPlusLogarithmTerm=1) ∧
    (∃ env : String → K, conditionATimesBTimesLogarithmIsInteger.Holds I env ∧ ¬ conditionATimesVIsInteger.Holds I env ∧
        (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) uTimesExponentialOfAVPlusLogarithmTerm) ∧ eval I env uTimesExponentialOfAVPlusLogarithmTerm=1) := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  have halves : (2:K)⁻¹ + 2⁻¹=1 := by ring
  have half := not_exists_toInt_half I
  constructor
  · refine ⟨sampleWithGivenFZV E 1 0,?_,?_,?_,?_⟩
    · simp [Condition.Holds,sampleWithGivenFZV,Defined,eval,zero]
    · simpa [Condition.Holds,sampleWithGivenFZV,Defined,eval,he.1,he.2] using half
    · filter_upwards with z
      simp [sampleWithGivenFZV,Defined,eval,h1.1,h1.2,zero]
    · simp [sampleWithGivenFZV,eval,h1.2,zero]
  · refine ⟨sampleWithGivenFZV 1 E (1/2),?_,?_,?_,?_⟩
    · simp [Condition.Holds,sampleWithGivenFZV,Defined,eval,h1.1,h1.2,zero]
    · simpa [Condition.Holds,sampleWithGivenFZV,Defined,eval] using half
    · filter_upwards with z
      simp [sampleWithGivenFZV,Defined,eval,he.1,he.2,halves,one]
    · simp [sampleWithGivenFZV,eval,he.2,halves,one]

end

end OSR.Toolkit
