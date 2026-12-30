module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.PrincipalValues.Transfer
public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section

/-! # A nonzero polynomial has a degree; the zero polynomial has a primitive

`PolyQ` by itself says neither that an `Expon` call has a value nor that the
nested `Coeff[..., Expon[...]]` is defined. The distinction is at the
polynomial value, not at an isolated zero of the polynomial function.
-/

namespace OSR.Toolkit.PolynomialDegreeAtZero
open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Filter Topology Polynomial

variable {K : Type} [Field K] [CharZero K]

/-- Use the exact registered degree domain, not the totalized `natDegree`. -/
theorem degree_defined_iff (E : HeadInterpretation K) {f : PartialFunction K}
    (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) (hf : IsPolynomialFunction f) :
    E.bindDefined polynomialDegree.sym [f] [] ↔ polynomialOfFunction f.val ≠ 0 := by
  exact (hX.2 [f] []).trans ⟨And.right, fun hn => ⟨hf, hn⟩⟩

omit [CharZero K] in
/-- A defined polynomial has all values zero exactly when its representing
polynomial is zero. This is not the test `P(t)=0` at one source point. -/
theorem polynomial_eq_zero_iff [Infinite K] {f : PartialFunction K} (hf : IsPolynomialFunction f) :
    polynomialOfFunction f.val = 0 ↔ ∀ t, f.val t = 0 := by
  obtain ⟨p, hp⟩ := hf
  have he : polynomialOfFunction f.val = p := polynomialOfFunction_eq fun v => (hp v).2
  constructor
  · intro h t
    have hp0 : p = 0 := he.symm.trans h
    simpa [hp0] using (hp t).2
  · intro h
    exact polynomialOfFunction_eq (p := 0) fun v => by simpa using h v

/-- When the leading-coefficient expression can evaluate its degree argument,
the coefficient itself is automatically defined by `PolyQ`. -/
theorem leading_coefficient_defined (E : HeadInterpretation K) {f : PartialFunction K}
    (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hf : IsPolynomialFunction f) (hn : polynomialOfFunction f.val ≠ 0) :
    E.bindDefined polynomialDegree.sym [f] [] ∧
      E.bindDefined polynomialCoefficient.sym [f] [E.bind polynomialDegree.sym [f.val] []] := by
  refine ⟨(degree_defined_iff E hX hf).2 hn, ?_⟩
  rw [exponent_head_eq_natDegree hX f]
  exact (coefficient_head_eq_polynomial_coeff hC hf _ rfl).1

abbrev weight (name x : String) : Expr := .fn name (.args [.var x])
noncomputable abbrev degree (name x : String) : Expr := .bind polynomialDegree.sym x (.args [weight name x]) (.args [])
noncomputable abbrev leadingCoefficient (name x : String) : Expr :=
  .bind polynomialCoefficient.sym x (.args [weight name x]) (.args [degree name x])

/-- A selector evaluating the degree already ensures the nested coefficient
    has a value; no second condition on the polynomial is required. -/
theorem leading_coefficient_of_degree {I : FieldInterpretation K} {P : PowerExtension I}
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    {env : String → K} {name x : String}
    (h : DefinedWithPowers I P env (degree name x)) :
    DefinedWithPowers I P env (leadingCoefficient name x) := by
  let f : PartialFunction K := ⟨fun u => eval I (Function.update env x u) (weight name x),
    fun u => Defined I (Function.update env x u) (weight name x)⟩
  have hp := (hX.2 [f] []).1 h.2.2
  exact ⟨⟨h, trivial⟩, h.2.1, (leading_coefficient_defined I.ext hX hC hp.1 hp.2).2⟩

/-- The same implication for conditions read using complex principal values. -/
theorem leading_coefficient_of_degree_principal {I : FieldInterpretation K} {P : PowerExtension I}
    {V : PrincipalDomain K}
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    {env : String → K} {name x : String} {varying : List String}
    (h : HasValueOffCuts I P V varying env (degree name x)) :
    HasValueOffCuts I P V varying env (leadingCoefficient name x) := by
  let f : PartialFunction K := ⟨fun u => eval I (Function.update env x u) (weight name x),
    fun u => Defined I (Function.update env x u) (weight name x)⟩
  have hp := (hX.2 [f] []).1 h.2.2
  exact ⟨⟨h, trivial⟩, h.2.1, (leading_coefficient_defined I.ext hX hC hp.1 hp.2).2⟩

abbrev zeroTest (name x : String) : Condition :=
  .pred identicallyEqual.sym x (.args [weight name x, .int 0]) (.args [])

/-- Express the zero chart using the existing function identity predicate. -/
def zeroPrimitive (r : CalculusRule) (name : String) : CalculusRule := { r with
  id := r.id ++ "AtZeroPolynomial"
  shape := .antideriv
  conditions := [zeroTest name r.x]
  result := .int 0
  integrals := []
  substs := []
  offCutReal := []
  offCutComplex := []
  excluded := [] }

omit [CharZero K] in
/-- The identity predicate supplies the polynomial weight at every argument.
Neither the surrounding factors nor their domains are changed. -/
theorem zeroTest_values {I : FieldInterpretation K} {P : PowerExtension I}
    (hI : I.ext.GivesMeaning identicallyEqual.sym identicallyEqualMeaning)
    {env : String → K} {name x : String}
    (h : ConditionHoldsWithPowers I P env (zeroTest name x)) : ∀ t, I.ext.fn name [t] = 0 := by
  intro t
  have h' := (hI _ _).1 h.2.2 t
  simpa [zeroTest, evalBodiesAsFunctionsWithPowers, weight, evalWithPowers,
    evalArgumentsWithPowers] using h'.2.2

omit [CharZero K] in
/-- The principal-value reading gives the same identity for a unary weight. -/
theorem zeroTest_values_principal {I : FieldInterpretation K} {P : PowerExtension I} {V : PrincipalDomain K}
    (hI : I.ext.GivesMeaning identicallyEqual.sym identicallyEqualMeaning)
    {env : String → K} {name x : String}
    (h : ConditionHoldsWithPrincipalValues I P V env (zeroTest name x)) : ∀ t, I.ext.fn name [t] = 0 := by
  intro t
  have h' := (hI _ _).1 h.2.2 t
  simpa [zeroTest, evalBodiesOffCuts, weight, evalWithPowers,
    evalArgumentsWithPowers] using h'.2.2

section Primitive
variable {L : Type} [NontriviallyNormedField L] {I : FieldInterpretation L} {P : PowerExtension I}

/-- A constant-zero result is valid on the original local source whenever its
polynomial weight vanishes. There is no condition on roots or powers in the
other factors beyond definedness of the original source. -/
theorem zero_primitive_on_domain {C : (String → L) → Condition → Prop} {D : (String → L) → Expr → Prop}
    (r : CalculusRule) (name : String)
    (hz : ∀ env, C env (zeroTest name r.x) → ∀ t, I.ext.fn name [t] = 0)
    (hF : ∀ env t, I.ext.fn name [t] = 0 → evalWithPowers I P (Function.update env r.x t) r.body = 0)
    (h0 : ∀ env, D env (.int 0)) :
    (zeroPrimitive r name).HoldsOnDomain I P D C r.body := by
  intro env hc t _
  refine ⟨.of_forall fun u => h0 _, ?_⟩
  simp only [zeroPrimitive]
  rw [hF env t (hz env (hc _ (by simp [zeroPrimitive])) t)]
  simpa [evalWithPowers] using hasDerivAt_const t (0 : L)

end Primitive
end OSR.Toolkit.PolynomialDegreeAtZero
