module

public import OSR.Heads.Polynomial
public import OSR.Toolkit.ConditionWeakening
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! The original selector `Expon(P) = Expon(Q) - 1` already supplies the
nonzero denominator checks for extraction of a multiple of `Q'`. -/

namespace OSR.Toolkit

open OSR OSR.FractionalPower OSR.Heads

/-- The function argument of one of the polynomial heads. -/
def degreePolynomial (f : String) : Expr := .fn f (.args [.var "x"])

/-- The written degree binder. -/
def writtenDegree (f : String) : Expr :=
  .bind ⟨"rubi1", "Expon"⟩ "x" (.args [degreePolynomial f]) .nil

/-- The written leading-coefficient binder. -/
def writtenLeading (f : String) : Expr :=
  .bind ⟨"rubi1", "Coeff"⟩ "x" (.args [degreePolynomial f]) (.args [writtenDegree f])

/-- `f` is a polynomial. -/
def polynomialTest (f : String) : Condition :=
  .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [degreePolynomial f]) .nil

/-- The degree selector appearing inside the result's `Condition`. -/
def derivativeDegreeTest : Condition :=
  .eq (writtenDegree "Pm") (.app2 .sub (writtenDegree "Qn") (.int 1))

/-- The degree is positive, the leading coefficient cannot vanish, and the
leading coefficient of the numerator is defined. These are consequences of the
printed degree equality and polynomial tests, not additional conditions. -/
theorem degree_tests_imply_written_guards {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) :
    ConditionsImply I P [polynomialTest "Pm", polynomialTest "Qn", derivativeDegreeTest]
      [.ne (writtenDegree "Qn") (.int 0), .ne (writtenLeading "Qn") (.int 0),
        .defined (writtenLeading "Pm")] := by
  intro env h
  have hp := h (polynomialTest "Pm") (by simp)
  have hq := h (polynomialTest "Qn") (by simp)
  have he := h derivativeDegreeTest (by simp)
  simp only [polynomialTest, degreePolynomial, derivativeDegreeTest, writtenDegree] at hp hq he
  read_rule at hp hq he
  let f : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "Pm" [v], fun v => I.ext.fnDefined "Pm" [v]⟩
  let g : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "Qn" [v], fun v => I.ext.fnDefined "Qn" [v]⟩
  have hf : IsPolynomialFunction f := (hP _ _).1 hp.2
  have hg : IsPolynomialFunction g := (hP _ _).1 hq.2
  have hdg : I.ext.bindDefined polynomialDegree.sym [g] [] := he.2.1.2
  have hde : I.ext.bind polynomialDegree.sym [f.val] [] =
      I.ext.bind polynomialDegree.sym [g.val] [] - 1 := he.2.2
  have ef := exponent_head_eq_natDegree hX f
  have eg := exponent_head_eq_natDegree hX g
  have n0 : (polynomialOfFunction g.val).natDegree ≠ 0 := by
    intro hz
    rw [ef, eg, hz, Nat.cast_zero, eq_sub_iff_add_eq] at hde
    exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (by simpa [Nat.cast_succ] using hde)
  have hlf := coefficient_head_eq_polynomial_coeff hC hf _ ef
  have hlg := coefficient_head_eq_polynomial_coeff hC hg _ eg
  have hq0 : polynomialOfFunction g.val ≠ 0 := ((hX.2 _ _).1 hdg).2
  have hl0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;>
    simp only [writtenLeading, writtenDegree, degreePolynomial] <;> read_rule
  · refine ⟨he.2.1, ?_⟩
    change I.ext.bind polynomialDegree.sym [g.val] [] ≠ 0
    rw [eg]
    exact Nat.cast_ne_zero.mpr n0
  · refine ⟨⟨he.2.1, hq.1, hlg.1⟩, ?_⟩
    change I.ext.bind polynomialCoefficient.sym [g.val]
      [I.ext.bind polynomialDegree.sym [g.val] []] ≠ 0
    rw [hlg.2]
    exact hl0
  · exact ⟨he.1, hp.1, hlf.1⟩

end OSR.Toolkit
