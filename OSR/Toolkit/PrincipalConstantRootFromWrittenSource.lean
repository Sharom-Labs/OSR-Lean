module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.Toolkit
import OSR.FractionalPower.WithExt

@[expose] public section

/-! # Constant principal roots and guards supplied by a regular source

A quotient inside a constant radicand must still have a value, even on a
principal-value statement. In some reductions the old certificate also
requires a coefficient to be nonzero, but setting it to zero makes the
entire source undefined. Its nonzeroness can then be supplied at the actual
source point rather than imposed as a parameter selector.
-/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

noncomputable abbrev principalI (E : HeadInterpretation ℂ) := FieldInterpretation.complex.withHeadInterpretation E
noncomputable abbrev principalP (E : HeadInterpretation ℂ) := PowerExtension.complexWithHeads E
noncomputable abbrev principalCondition (E : HeadInterpretation ℂ) :=
  ConditionHoldsWithPrincipalValues (principalI E) (principalP E) .complex
noncomputable abbrev principalValue (E : HeadInterpretation ℂ) (varying : List String) :=
  HasValueOffCuts (principalI E) (principalP E) .complex varying

/-- In a condition, the square root of a defined constant has a principal
value without a sign or a nonzero-radicand condition. -/
theorem constant_square_root_hasValue (E : HeadInterpretation ℂ) {env : String → ℂ} {A : Expr}
    (h : principalValue E [] env A) :
    principalCondition E env (.defined (.app2 .root A (.int 2))) := by
  have hc : A.variesWith [] = false := by simp [Expr.variesWith]
  change principalValue E [] env (.app2 .root A (.int 2))
  refine ⟨h, trivial, ?_⟩
  simp only [hc, evalWithPowers, PrincipalDomain.complex]
  exact (intValue?_eq_some_iff _ _).2 rfl

/-- In particular, a parameter reciprocal in the radicand just needs its
literal denominator to have a nonzero value. -/
theorem parameter_inverse_hasValue (E : HeadInterpretation ℂ) (env : String → ℂ) {name : String}
    (h : env name ≠ 0) : principalValue E [] env (.pow (.var name) (.int (-1))) := by
  refine ⟨trivial, trivial, .inl ⟨rfl, -1, ?_, fun _ => h⟩⟩
  exact (principalI E).toInt?_cast (-1)

/-- The negative integer exponent on a source pole still requires a nonzero
value of its base, independently of the principal cut convention. -/
theorem principal_inverse_base_ne (E : HeadInterpretation ℂ) {varying : List String}
    {env : String → ℂ} {A : Expr} (h : principalValue E varying env (.pow A (.int (-1)))) :
    evalWithPowers (principalI E) (principalP E) env A ≠ 0 := by
  rcases h.2.2 with ⟨_, n, hn, hp⟩ | hp
  · have hn' := ((principalI E).toInt?_eq _ _).1 hn
    have hi : n = -1 := by
      have hval : (-1 : ℂ) = (n : ℂ) := by
        simpa [evalWithPowers, principalI, FieldInterpretation.complex,
          FieldInterpretation.withHeadInterpretation] using hn'
      exact_mod_cast hval.symm
    exact hp (by norm_num [hi])
  · by_cases hv : A.variesWith varying = true
    · have hp' : (principalP E).powDefined (evalWithPowers (principalI E) (principalP E) env A) (-1) := by
        simpa [hv, evalWithPowers] using hp
      exact (PowerDerivativeLaws.complexWithHeads E).ne_zero _ _ hp'
    · have hfalse : A.variesWith varying = false := by
        cases hb : A.variesWith varying <;> simp_all
      simpa [hfalse, PrincipalDomain.complex] using hp

/-- Transport a reduction's conditions using the same local source premise
that is passed to the old certificate. The expressions, heads, and every
claimed residual are unchanged. This version does not add or remove cuts. -/
theorem principal_reduction_conditions_from_source {r : CalculusRule} {hs : List HeadSemantics}
    {cs : List Condition} (hshape : r.shape = .antiderivRec)
    (hcut : r.offCutComplex = []) (hex : r.excluded = [])
    (derive : ∀ E : HeadInterpretation ℂ, ∀ env t,
      (∀ s ∈ cs, principalCondition E env s) →
      (∀ᶠ u in 𝓝 t, principalValue E r.varyingVariables (Function.update env r.x u) r.body) →
      ∀ s ∈ r.conditions, principalCondition E env s)
    (h : r.HoldsForAllExponentsWithHeads hs .complex) :
    ({r with conditions := cs}).HoldsForAllExponentsWithHeads hs .complex := by
  refine ⟨h.1, fun E hE => ?_⟩
  have hR := (h.2 E hE).2.2
  simp only [hcut, hex, undefinedOnBranchCutsOf, undefinedAtZerosOf] at hR
  refine ⟨fun hne => (hne hcut).elim, ?_, ?_⟩
  · intro env hcs t hF e he
    simp only [hex, List.not_mem_nil] at he
  · dsimp only
    simp only [hcut, hex, undefinedOnBranchCutsOf, undefinedAtZerosOf]
    change ({r with conditions := cs}).HoldsOnDomain (principalI E) (principalP E)
      (principalValue E r.varyingVariables) (principalCondition E) r.body
    simp only [CalculusRule.HoldsOnDomain, hshape] at hR ⊢
    intro env hc t hF
    exact hR env (derive E env t hc hF) t hF

/-- Positivity in the complex comparison sense makes both factors nonzero;
no ordering on the individual factors is needed. -/
theorem nonzero_factors_of_pos_product {u v : ℂ} (h : 0 < (u*v).re) : u ≠ 0 ∧ v ≠ 0 := by
  constructor <;> intro hz <;> simp [hz] at h

/-- A vanishing leading coefficient of a binomial denominator cannot occur
on a regular source where the proportionality selector and nonzero slope
force the constant coefficient to vanish as well. -/
theorem leading_ne_of_proportional_binomial {K : Type} [Field K] {a c d e x : K}
    (he : e ≠ 0) (h : c*d^2-a*e^2 = 0) (hQ : a+c*x^4 ≠ 0) : c ≠ 0 := by
  intro hc
  have ha : a = 0 := by
    exact (mul_eq_zero.mp (by simpa [hc] using h : a*e^2 = 0)).resolve_right (pow_ne_zero _ he)
  exact hQ (by simp [ha, hc])

end OSR.Toolkit
