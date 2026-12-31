module

public import OSR.Heads.PolyLog
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialCothReflection

@[expose] public section

/-! # The rules for a logarithm of coth on the reflected chart

The constant may be zero, so these rules take `Log[Coth[c+d*x]]`, which the
rules on the direct chart leave open. -/

namespace OSR.RubiExtension.Logarithms

open OSR.Calculus

/-- Unweighted Coth logarithm with a reflected exponential slope and an optional constant. -/
noncomputable def rubiExtension03_05CothLogExponentialReflectedBase : CalculusRule where
  id := "integration.rubiExtension03_05CothLogExponentialReflectedBase"
  shape := .antideriv
  x := "x"
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))])) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))])))) (.pow (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.int (-1))))))
  integrals := []
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .mul (.var "d") (.app2 .add (.var "a") (.var "b"))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 32
  description := "Unweighted Coth logarithm with a reflected exponential slope and an optional constant"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05CothLogExponentialReflectedBase.heads : List OSR.HeadSemantics := [OSR.Heads.polyLog]

/-- Positive affine power times a reflected-chart Coth logarithm with an optional constant. -/
noncomputable def rubiExtension03_05CothLogExponentialReflectedWeight : CalculusRule where
  id := "integration.rubiExtension03_05CothLogExponentialReflectedWeight"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))))))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x")))))))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int 0), .ne (.app2 .mul (.var "f") (.app2 .add (.var "a") (.var "b"))) (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 33
  description := "Positive affine power times a reflected-chart Coth logarithm with an optional constant"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05CothLogExponentialReflectedWeight.heads : List OSR.HeadSemantics := []

theorem rubiExtension03_05CothLogExponentialReflectedBase_translated_real
    (a b c d x : ℝ) (hd : d ≠ 0) (hB : a+b ≠ 0)
    (hu : (a-b)*Real.exp (2*(-c)+2*(-d)*x)/(a+b) < 1) (hv : Real.exp (2*(-c)+2*(-d)*x) < 1) :
    HasDerivAt (fun t => ((t * (((Real.log (a + (b * (RealFunctions.coth (c + (d * t)))))) + ((-1 : ℝ) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * (((a + ((-1 : ℝ) * b)) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t)))) * ((a + b))⁻¹)))))) + (Real.log ((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t)))))))) + ((-1 : ℝ) * (((Heads.realPolyLog (2 : ℝ) (((a + ((-1 : ℝ) * b)) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t)))) * ((a + b))⁻¹)) + ((-1 : ℝ) * (Heads.realPolyLog (2 : ℝ) (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t)))))) * (((2 : ℝ) * ((-1 : ℝ) * d)))⁻¹))))
      (Real.log (a + (b * (RealFunctions.coth (c + (d * x)))))) x := by
  have h := rubiExtension03_05CothLogExponentialReflectedBase_holds_real a b c d x hd hB hu hv
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul]

theorem rubiExtension03_05CothLogExponentialReflectedBase_translated_complex
    (a b c d x : ℂ) (hd : d ≠ 0) (hB : a+b ≠ 0)
    (hp : Complex.sinh (c+d*x) ≠ 0)
    (hU : a+b*ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane)
    (hu : (a-b)*Complex.exp (2*(-c)+2*(-d)*x)/(a+b) ∈ Heads.polyLogPlane) (hv : Complex.exp (2*(-c)+2*(-d)*x) ∈ Heads.polyLogPlane) :
    HasDerivAt (fun t => ((t * (((Complex.log (a + (b * (ComplexFunctions.coth (c + (d * t)))))) + ((-1 : ℂ) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (((a + ((-1 : ℂ) * b)) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t)))) * ((a + b))⁻¹)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t)))))))) + ((-1 : ℂ) * (((Heads.complexPolyLog (2 : ℂ) (((a + ((-1 : ℂ) * b)) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t)))) * ((a + b))⁻¹)) + ((-1 : ℂ) * (Heads.complexPolyLog (2 : ℂ) (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t)))))) * (((2 : ℂ) * ((-1 : ℂ) * d)))⁻¹))))
      (Complex.log (a + (b * (ComplexFunctions.coth (c + (d * x)))))) x := by
  have h := rubiExtension03_05CothLogExponentialReflectedBase_holds_complex a b c d x hd hB hp hU hu hv
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul]

theorem rubiExtension03_05CothLogExponentialReflectedWeight_translated_real
    (a b c d e f x : ℝ) (j : ℕ) (hf : f ≠ 0) (I1 : ℝ → ℝ) (I2 : ℝ → ℝ) (hB : a+b ≠ 0)
    (hu : (a-b)*Real.exp (2*(-c)+2*(-d)*x)/(a+b) < 1) (hv : Real.exp (2*(-c)+2*(-d)*x) < 1)
    (hI1 : HasDerivAt I1 (((e + ((f : ℝ) * x)) ^ j) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * (((a + ((-1 : ℝ) * b)) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * x)))) * ((a + b))⁻¹))))) x)
    (hI2 : HasDerivAt I2 (((e + ((f : ℝ) * x)) ^ j) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * x))))))) x) :
    HasDerivAt (fun t => ((((((e + ((f : ℝ) * t)) ^ (j+1)) * (((f : ℝ) * (((j : ℝ) + (0)) + (1 : ℝ))))⁻¹) * (((Real.log (a + (b * (RealFunctions.coth (c + (d * t)))))) + ((-1 : ℝ) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * (((a + ((-1 : ℝ) * b)) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t)))) * ((a + b))⁻¹)))))) + (Real.log ((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t)))))))) + (I1 t)) + ((-1 : ℝ) * (I2 t))))
      (((e + ((f : ℝ) * x)) ^ j) * (Real.log (a + (b * (RealFunctions.coth (c + (d * x))))))) x := by
  have h := rubiExtension03_05CothLogExponentialReflectedWeight_holds_real a b c d e f x j hf I1 I2 hB hu hv
    (by convert hI1 using 1; simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul])
    (by convert hI2 using 1; simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul])
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul]
  ring_nf

theorem rubiExtension03_05CothLogExponentialReflectedWeight_translated_complex
    (a b c d e f x : ℂ) (j : ℕ) (hf : f ≠ 0) (I1 : ℂ → ℂ) (I2 : ℂ → ℂ) (hB : a+b ≠ 0)
    (hp : Complex.sinh (c+d*x) ≠ 0)
    (hU : a+b*ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane)
    (hu : (a-b)*Complex.exp (2*(-c)+2*(-d)*x)/(a+b) ∈ Heads.polyLogPlane) (hv : Complex.exp (2*(-c)+2*(-d)*x) ∈ Heads.polyLogPlane)
    (hI1 : HasDerivAt I1 (((e + ((f : ℂ) * x)) ^ j) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (((a + ((-1 : ℂ) * b)) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * x)))) * ((a + b))⁻¹))))) x)
    (hI2 : HasDerivAt I2 (((e + ((f : ℂ) * x)) ^ j) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * x))))))) x) :
    HasDerivAt (fun t => ((((((e + ((f : ℂ) * t)) ^ (j+1)) * (((f : ℂ) * (((j : ℂ) + (0)) + (1 : ℂ))))⁻¹) * (((Complex.log (a + (b * (ComplexFunctions.coth (c + (d * t)))))) + ((-1 : ℂ) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (((a + ((-1 : ℂ) * b)) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t)))) * ((a + b))⁻¹)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t)))))))) + (I1 t)) + ((-1 : ℂ) * (I2 t))))
      (((e + ((f : ℂ) * x)) ^ j) * (Complex.log (a + (b * (ComplexFunctions.coth (c + (d * x))))))) x := by
  have h := rubiExtension03_05CothLogExponentialReflectedWeight_holds_complex a b c d e f x j hf I1 I2 hB hp hU hu hv
    (by convert hI1 using 1; simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul])
    (by convert hI2 using 1; simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul])
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul]
  ring_nf

end OSR.RubiExtension.Logarithms
