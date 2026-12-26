module

public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules006To020

@[expose] public section

/-! # Root-free rewrites of a constrained sextic -/

namespace OSR.Rubi

open OSR.Heads OSR.Calculus

/-- A coefficient of the sextic, independent of the integration variable. -/
def sexticCoeff (n : ℤ) : Expr :=
  .bind ⟨"rubi1", "Coeff"⟩ "x" (.args [.fn "Q6" (.args [.var "x"])]) (.args [.int n])

def sexticNormalized (zero : Bool) : Expr :=
  let x : Expr := .var "x"
  let x2 : Expr := .pow x (.int 2)
  let x3 : Expr := .pow x (.int 3)
  if zero then
    .app2 .mul x3 (.app2 .add (.app2 .add (sexticCoeff 3) (.app2 .mul (sexticCoeff 4) x))
      (.app2 .mul (sexticCoeff 6) x3))
  else
    .app2 .add (.app2 .div (.pow (.app2 .add (sexticCoeff 0)
      (.app2 .div (.app2 .mul (sexticCoeff 2) x2) (.int 3))) (.int 3)) (.pow (sexticCoeff 0) (.int 2)))
      (.app2 .mul (sexticCoeff 3) x3)

/-- Split only on the constant coefficient. No radical or new point restriction is needed. -/
def sexticPowerVariant (zero : Bool) (suffix : String) : CalculusRule :=
  let r := rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting
  { r with
    id := r.id ++ suffix
    result := .var "I1"
    integrals := [("I1", .app2 .mul
      (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1))))
      (.pow (sexticNormalized zero) (.var "p")))]
    conditions := r.conditions ++ [if zero then .eq (sexticCoeff 0) (.int 0) else .ne (sexticCoeff 0) (.int 0)] }

/-- A sextic with nonzero constant term is the cube of a quadratic divided by the
square of the constant coefficient, plus its cubic term. -/
def rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticCube : CalculusRule :=
  sexticPowerVariant false "QuadraticCube"

/-- If the constant coefficient vanishes, the quadratic coefficient vanishes too. Factor out `x³`. -/
def rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant : CalculusRule :=
  sexticPowerVariant true "ZeroConstant"

noncomputable def sexticPowerHeads : List HeadSemantics := [isPolynomial, polynomialCoefficient, polynomialDegree]

noncomputable def rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticCube.heads := sexticPowerHeads

noncomputable def rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingZeroConstant.heads := sexticPowerHeads

end OSR.Rubi
