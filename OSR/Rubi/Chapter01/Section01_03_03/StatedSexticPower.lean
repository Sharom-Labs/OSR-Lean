module

public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules006To020

@[expose] public section

/-! # Factoring a constrained sextic -/

namespace OSR.Rubi

open OSR.Heads OSR.Calculus

/-- A coefficient of the sextic, independent of the integration variable. -/
def sexticCoeff (n : ℤ) : Expr :=
  .bind ⟨"rubi1", "Coeff"⟩ "x" (.args [.fn "Q6" (.args [.var "x"])]) (.args [.int n])

/-- The zero-constant sextic with its `x³` factor exposed. -/
def sexticZeroFactor : Expr :=
  let x : Expr := .var "x"
  let x3 : Expr := .pow x (.int 3)
  .app2 .mul x3 (.app2 .add (.app2 .add (sexticCoeff 3) (.app2 .mul (sexticCoeff 4) x))
    (.app2 .mul (sexticCoeff 6) x3))

/-- The cube root of unity used in the second and third quadratic factors. -/
def sexticOmega : Expr :=
  .app1 .exp (.app2 .div (.app2 .mul (.app2 .mul (.int 2) (.const .pi)) (.head ⟨"nums1", "i"⟩ (.args []))) (.int 3))

/-- A quadratic factor with a specified multiplier of the linear coefficient. -/
def sexticQuadratic (w : Expr) : Expr :=
  let x : Expr := .var "x"
  .app2 .add (.app2 .add (sexticCoeff 0)
    (.app2 .div (.app2 .mul (sexticCoeff 2) (.pow x (.int 2))) (.int 3)))
    (.app2 .mul (.app2 .mul w (.var "k")) x)

/-- The chosen linear coefficient may be any cube root of `a² d`. -/
def sexticLinearCoefficientCondition : Condition :=
  .eq (.pow (.var "k") (.int 3)) (.app2 .mul (.pow (sexticCoeff 0) (.int 2)) (sexticCoeff 3))

/-- For a nonzero constant coefficient, split the sextic into three quadratics.
The normalization `a^(-2p)` compensates for the product being `a² Q6`. -/
def rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticFactors : CalculusRule :=
  let r := rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting
  let x : Expr := .var "x"
  let p : Expr := .var "p"
  let qp := fun w => Expr.pow (sexticQuadratic w) p
  { r with
    id := r.id ++ "QuadraticFactors"
    result := .app2 .mul (.pow (sexticCoeff 0) (.app2 .mul (.int (-2)) p)) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.fn "P" (.args [x])) (.pow (.fn "Q" (.args [x])) (.int (-1))))
      (.app2 .mul (.app2 .mul (qp (.int 1)) (qp sexticOmega)) (qp (.pow sexticOmega (.int 2)))))]
    independent := r.independent ++ ["k"]
    conditions := r.conditions ++ [.ne (sexticCoeff 0) (.int 0), sexticLinearCoefficientCondition] }

/-- If the constant coefficient vanishes, the quadratic coefficient vanishes too. Factor out `x³`. -/
def rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant : CalculusRule :=
  let r := rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting
  { r with
    id := r.id ++ "ZeroConstant"
    result := .var "I1"
    integrals := [("I1", .app2 .mul
      (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1))))
      (.pow sexticZeroFactor (.var "p")))]
    conditions := r.conditions ++ [.eq (sexticCoeff 0) (.int 0)] }

noncomputable def rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticFactors.heads :=
  rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads

noncomputable def rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads : List HeadSemantics :=
  [isPolynomial, polynomialCoefficient, polynomialDegree]

/-- The product of the conjugate quadratic factors, written with real coefficients. -/
def sexticConjugateProduct : Expr :=
  let x : Expr := .var "x"
  let u := Expr.app2 .add (sexticCoeff 0)
    (.app2 .div (.app2 .mul (sexticCoeff 2) (.pow x (.int 2))) (.int 3))
  let y := Expr.app2 .mul (.var "k") x
  .app2 .add (.app2 .add (.pow u (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul u y))) (.pow y (.int 2))

/-- Pair the conjugate factors over ℝ, keeping the remaining quadratic separate. -/
def rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingRealFactors : CalculusRule :=
  let r := rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticFactors
  let x : Expr := .var "x"
  let p : Expr := .var "p"
  { r with id := rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.id ++ "RealFactors"
           integrals := [("I1", .app2 .mul (.app2 .mul (.fn "P" (.args [x])) (.pow (.fn "Q" (.args [x])) (.int (-1))))
             (.app2 .mul (.pow (sexticQuadratic (.int 1)) p) (.pow sexticConjugateProduct p)))] }

noncomputable def rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingRealFactors.heads : List HeadSemantics :=
  rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads

end OSR.Rubi
