module

public import OSR.Heads.PolyLog
import OSR.RubiExtension.Chapter03.Section03_05.CothLogComplement
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialHyperbolicLog
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialMobiusLog
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialReflection

@[expose] public section

namespace OSR.RubiExtension.Logarithms

theorem rubiExtension03_05TanLogExponentialBase_translated_complex
    (a b c d x : ℂ) (hd : d ≠ 0) (hB : a+b*Complex.I ≠ 0)
    (hp : Complex.cos (c+d*x) ≠ 0)
    (hU : a+b*Complex.tan (c+d*x) ∈ Complex.slitPlane)
    (hu : -(a-b*Complex.I)*Complex.exp (2*Complex.I*c+2*Complex.I*d*x)/(a+b*Complex.I) ∈ Heads.polyLogPlane) (hv : -Complex.exp (2*Complex.I*c+2*Complex.I*d*x) ∈ Heads.polyLogPlane) :
    HasDerivAt (fun t => ((t * (((Complex.log (a + (b * (Complex.tan (c + (d * t)))))) + ((-1 : ℂ) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((((-1 : ℂ) * (a + ((-1 : ℂ) * (b * Complex.I)))) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * t)))) * ((a + (b * Complex.I)))⁻¹)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * t))))))))) + ((-1 : ℂ) * (((Heads.complexPolyLog (2 : ℂ) ((((-1 : ℂ) * (a + ((-1 : ℂ) * (b * Complex.I)))) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * t)))) * ((a + (b * Complex.I)))⁻¹)) + ((-1 : ℂ) * (Heads.complexPolyLog (2 : ℂ) ((-1 : ℂ) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * t))))))) * ((((2 : ℂ) * Complex.I) * d))⁻¹))))
      (Complex.log (a + (b * (Complex.tan (c + (d * x)))))) x := by
  have h := rubiExtension03_05TanLogExponentialBase_holds_complex a b c d x hd hB hp hU hu hv
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05TanLogExponentialWeight_translated_complex
    (a b c d e f x : ℂ) (j : ℕ) (hf : f ≠ 0) (I1 : ℂ → ℂ) (I2 : ℂ → ℂ) (hB : a+b*Complex.I ≠ 0)
    (hp : Complex.cos (c+d*x) ≠ 0)
    (hU : a+b*Complex.tan (c+d*x) ∈ Complex.slitPlane)
    (hu : -(a-b*Complex.I)*Complex.exp (2*Complex.I*c+2*Complex.I*d*x)/(a+b*Complex.I) ∈ Heads.polyLogPlane) (hv : -Complex.exp (2*Complex.I*c+2*Complex.I*d*x) ∈ Heads.polyLogPlane)
    (hI1 : HasDerivAt I1 (((e + ((f : ℂ) * x)) ^ j) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((((-1 : ℂ) * (a + ((-1 : ℂ) * (b * Complex.I)))) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * x)))) * ((a + (b * Complex.I)))⁻¹))))) x)
    (hI2 : HasDerivAt I2 (((e + ((f : ℂ) * x)) ^ j) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * x)))))))) x) :
    HasDerivAt (fun t => ((((((e + ((f : ℂ) * t)) ^ (j+1)) * (((f : ℂ) * (((j : ℂ) + (0)) + (1 : ℂ))))⁻¹) * (((Complex.log (a + (b * (Complex.tan (c + (d * t)))))) + ((-1 : ℂ) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((((-1 : ℂ) * (a + ((-1 : ℂ) * (b * Complex.I)))) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * t)))) * ((a + (b * Complex.I)))⁻¹)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * t))))))))) + (I1 t)) + ((-1 : ℂ) * (I2 t))))
      (((e + ((f : ℂ) * x)) ^ j) * (Complex.log (a + (b * (Complex.tan (c + (d * x))))))) x := by
  have h := rubiExtension03_05TanLogExponentialWeight_holds_complex a b c d e f x j hf I1 I2 hB hp hU hu hv
    (by convert hI1 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
    (by convert hI2 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05CotLogExponentialBase_translated_complex
    (a b c d x : ℂ) (hd : d ≠ 0) (hB : a-b*Complex.I ≠ 0)
    (hp : Complex.sin (c+d*x) ≠ 0)
    (hU : a+b*Complex.cot (c+d*x) ∈ Complex.slitPlane)
    (hu : (a+b*Complex.I)*Complex.exp (2*Complex.I*c+2*Complex.I*d*x)/(a-b*Complex.I) ∈ Heads.polyLogPlane) (hv : Complex.exp (2*Complex.I*c+2*Complex.I*d*x) ∈ Heads.polyLogPlane) :
    HasDerivAt (fun t => ((t * (((Complex.log (a + (b * (Complex.cot (c + (d * t)))))) + ((-1 : ℂ) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (((a + (b * Complex.I)) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * t)))) * ((a + ((-1 : ℂ) * (b * Complex.I))))⁻¹)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * t)))))))) + ((-1 : ℂ) * (((Heads.complexPolyLog (2 : ℂ) (((a + (b * Complex.I)) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * t)))) * ((a + ((-1 : ℂ) * (b * Complex.I))))⁻¹)) + ((-1 : ℂ) * (Heads.complexPolyLog (2 : ℂ) (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * t)))))) * ((((2 : ℂ) * Complex.I) * d))⁻¹))))
      (Complex.log (a + (b * (Complex.cot (c + (d * x)))))) x := by
  have h := rubiExtension03_05CotLogExponentialBase_holds_complex a b c d x hd hB hp hU hu hv
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05CotLogExponentialWeight_translated_complex
    (a b c d e f x : ℂ) (j : ℕ) (hf : f ≠ 0) (I1 : ℂ → ℂ) (I2 : ℂ → ℂ) (hB : a-b*Complex.I ≠ 0)
    (hp : Complex.sin (c+d*x) ≠ 0)
    (hU : a+b*Complex.cot (c+d*x) ∈ Complex.slitPlane)
    (hu : (a+b*Complex.I)*Complex.exp (2*Complex.I*c+2*Complex.I*d*x)/(a-b*Complex.I) ∈ Heads.polyLogPlane) (hv : Complex.exp (2*Complex.I*c+2*Complex.I*d*x) ∈ Heads.polyLogPlane)
    (hI1 : HasDerivAt I1 (((e + ((f : ℂ) * x)) ^ j) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (((a + (b * Complex.I)) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * x)))) * ((a + ((-1 : ℂ) * (b * Complex.I))))⁻¹))))) x)
    (hI2 : HasDerivAt I2 (((e + ((f : ℂ) * x)) ^ j) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * x))))))) x) :
    HasDerivAt (fun t => ((((((e + ((f : ℂ) * t)) ^ (j+1)) * (((f : ℂ) * (((j : ℂ) + (0)) + (1 : ℂ))))⁻¹) * (((Complex.log (a + (b * (Complex.cot (c + (d * t)))))) + ((-1 : ℂ) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (((a + (b * Complex.I)) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * t)))) * ((a + ((-1 : ℂ) * (b * Complex.I))))⁻¹)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp ((((2 : ℂ) * Complex.I) * c) + ((((2 : ℂ) * Complex.I) * d) * t)))))))) + (I1 t)) + ((-1 : ℂ) * (I2 t))))
      (((e + ((f : ℂ) * x)) ^ j) * (Complex.log (a + (b * (Complex.cot (c + (d * x))))))) x := by
  have h := rubiExtension03_05CotLogExponentialWeight_holds_complex a b c d e f x j hf I1 I2 hB hp hU hu hv
    (by convert hI1 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
    (by convert hI2 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05TanhLogExponentialReflectedBase_translated_real
    (a b c d x : ℝ) (hd : d ≠ 0) (hB : a+b ≠ 0) (_hSign : a-b ≤ 0)
    (hu : -(a-b)*Real.exp (2*(-c)+2*(-d)*x)/(a+b) < 1) :
    HasDerivAt (fun t => ((t * (((Real.log (a + (b * (Real.tanh (c + (d * t)))))) + ((-1 : ℝ) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((((-1 : ℝ) * (a + ((-1 : ℝ) * b))) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t)))) * ((a + b))⁻¹)))))) + (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((-1 : ℝ) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t))))))))) + ((-1 : ℝ) * (((Heads.realPolyLog (2 : ℝ) ((((-1 : ℝ) * (a + ((-1 : ℝ) * b))) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t)))) * ((a + b))⁻¹)) + ((-1 : ℝ) * (Heads.realPolyLog (2 : ℝ) ((-1 : ℝ) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t))))))) * (((2 : ℝ) * ((-1 : ℝ) * d)))⁻¹))))
      (Real.log (a + (b * (Real.tanh (c + (d * x)))))) x := by
  have h := rubiExtension03_05TanhLogExponentialReflectedBase_holds_real a b c d x hd hB hu (by linarith [Real.exp_pos (2*(-c)+2*(-d)*x)])
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05TanhLogExponentialReflectedBase_translated_complex
    (a b c d x : ℂ) (hd : d ≠ 0) (hB : a+b ≠ 0) (_hSign : ∃ q : ℝ, q ≤ 0 ∧ a-b = q)
    (hp : Complex.cosh (c+d*x) ≠ 0)
    (hU : a+b*Complex.tanh (c+d*x) ∈ Complex.slitPlane)
    (hu : -(a-b)*Complex.exp (2*(-c)+2*(-d)*x)/(a+b) ∈ Heads.polyLogPlane) (hv : -Complex.exp (2*(-c)+2*(-d)*x) ∈ Heads.polyLogPlane) :
    HasDerivAt (fun t => ((t * (((Complex.log (a + (b * (Complex.tanh (c + (d * t)))))) + ((-1 : ℂ) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((((-1 : ℂ) * (a + ((-1 : ℂ) * b))) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t)))) * ((a + b))⁻¹)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t))))))))) + ((-1 : ℂ) * (((Heads.complexPolyLog (2 : ℂ) ((((-1 : ℂ) * (a + ((-1 : ℂ) * b))) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t)))) * ((a + b))⁻¹)) + ((-1 : ℂ) * (Heads.complexPolyLog (2 : ℂ) ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t))))))) * (((2 : ℂ) * ((-1 : ℂ) * d)))⁻¹))))
      (Complex.log (a + (b * (Complex.tanh (c + (d * x)))))) x := by
  have h := rubiExtension03_05TanhLogExponentialReflectedBase_holds_complex a b c d x hd hB hp hU hu hv
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05TanhLogExponentialReflectedWeight_translated_real
    (a b c d e f x : ℝ) (j : ℕ) (hf : f ≠ 0) (I1 : ℝ → ℝ) (I2 : ℝ → ℝ) (hB : a+b ≠ 0) (_hSign : a-b ≤ 0)
    (hu : -(a-b)*Real.exp (2*(-c)+2*(-d)*x)/(a+b) < 1)
    (hI1 : HasDerivAt I1 (((e + ((f : ℝ) * x)) ^ j) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((((-1 : ℝ) * (a + ((-1 : ℝ) * b))) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * x)))) * ((a + b))⁻¹))))) x)
    (hI2 : HasDerivAt I2 (((e + ((f : ℝ) * x)) ^ j) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((-1 : ℝ) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * x)))))))) x) :
    HasDerivAt (fun t => ((((((e + ((f : ℝ) * t)) ^ (j+1)) * (((f : ℝ) * (((j : ℝ) + (0)) + (1 : ℝ))))⁻¹) * (((Real.log (a + (b * (Real.tanh (c + (d * t)))))) + ((-1 : ℝ) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((((-1 : ℝ) * (a + ((-1 : ℝ) * b))) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t)))) * ((a + b))⁻¹)))))) + (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((-1 : ℝ) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t))))))))) + (I1 t)) + ((-1 : ℝ) * (I2 t))))
      (((e + ((f : ℝ) * x)) ^ j) * (Real.log (a + (b * (Real.tanh (c + (d * x))))))) x := by
  have h := rubiExtension03_05TanhLogExponentialReflectedWeight_holds_real a b c d e f x j hf I1 I2 hB hu (by linarith [Real.exp_pos (2*(-c)+2*(-d)*x)])
    (by convert hI1 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
    (by convert hI2 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05TanhLogExponentialReflectedWeight_translated_complex
    (a b c d e f x : ℂ) (j : ℕ) (hf : f ≠ 0) (I1 : ℂ → ℂ) (I2 : ℂ → ℂ) (hB : a+b ≠ 0) (_hSign : ∃ q : ℝ, q ≤ 0 ∧ a-b = q)
    (hp : Complex.cosh (c+d*x) ≠ 0)
    (hU : a+b*Complex.tanh (c+d*x) ∈ Complex.slitPlane)
    (hu : -(a-b)*Complex.exp (2*(-c)+2*(-d)*x)/(a+b) ∈ Heads.polyLogPlane) (hv : -Complex.exp (2*(-c)+2*(-d)*x) ∈ Heads.polyLogPlane)
    (hI1 : HasDerivAt I1 (((e + ((f : ℂ) * x)) ^ j) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((((-1 : ℂ) * (a + ((-1 : ℂ) * b))) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * x)))) * ((a + b))⁻¹))))) x)
    (hI2 : HasDerivAt I2 (((e + ((f : ℂ) * x)) ^ j) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * x)))))))) x) :
    HasDerivAt (fun t => ((((((e + ((f : ℂ) * t)) ^ (j+1)) * (((f : ℂ) * (((j : ℂ) + (0)) + (1 : ℂ))))⁻¹) * (((Complex.log (a + (b * (Complex.tanh (c + (d * t)))))) + ((-1 : ℂ) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((((-1 : ℂ) * (a + ((-1 : ℂ) * b))) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t)))) * ((a + b))⁻¹)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t))))))))) + (I1 t)) + ((-1 : ℂ) * (I2 t))))
      (((e + ((f : ℂ) * x)) ^ j) * (Complex.log (a + (b * (Complex.tanh (c + (d * x))))))) x := by
  have h := rubiExtension03_05TanhLogExponentialReflectedWeight_holds_complex a b c d e f x j hf I1 I2 hB hp hU hu hv
    (by convert hI1 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
    (by convert hI2 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05TanhLogExponentialBase_translated_real
    (a b c d x : ℝ) (hd : d ≠ 0) (hB : a-b ≠ 0)
    (hu : -(a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1) :
    HasDerivAt (fun t => ((t * (((Real.log (a + (b * (Real.tanh (c + (d * t)))))) + ((-1 : ℝ) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((((-1 : ℝ) * (a + b)) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))) * ((a + ((-1 : ℝ) * b)))⁻¹)))))) + (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((-1 : ℝ) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t))))))))) + ((-1 : ℝ) * (((Heads.realPolyLog (2 : ℝ) ((((-1 : ℝ) * (a + b)) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))) * ((a + ((-1 : ℝ) * b)))⁻¹)) + ((-1 : ℝ) * (Heads.realPolyLog (2 : ℝ) ((-1 : ℝ) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t))))))) * (((2 : ℝ) * d))⁻¹))))
      (Real.log (a + (b * (Real.tanh (c + (d * x)))))) x := by
  have h := rubiExtension03_05TanhLogExponentialBase_holds_real a b c d x hd hB hu (by linarith [Real.exp_pos (2*c+2*d*x)])
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05TanhLogExponentialBase_translated_complex
    (a b c d x : ℂ) (hd : d ≠ 0) (hB : a-b ≠ 0)
    (hp : Complex.cosh (c+d*x) ≠ 0)
    (hU : a+b*Complex.tanh (c+d*x) ∈ Complex.slitPlane)
    (hu : -(a+b)*Complex.exp (2*c+2*d*x)/(a-b) ∈ Heads.polyLogPlane) (hv : -Complex.exp (2*c+2*d*x) ∈ Heads.polyLogPlane) :
    HasDerivAt (fun t => ((t * (((Complex.log (a + (b * (Complex.tanh (c + (d * t)))))) + ((-1 : ℂ) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((((-1 : ℂ) * (a + b)) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))) * ((a + ((-1 : ℂ) * b)))⁻¹)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t))))))))) + ((-1 : ℂ) * (((Heads.complexPolyLog (2 : ℂ) ((((-1 : ℂ) * (a + b)) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))) * ((a + ((-1 : ℂ) * b)))⁻¹)) + ((-1 : ℂ) * (Heads.complexPolyLog (2 : ℂ) ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t))))))) * (((2 : ℂ) * d))⁻¹))))
      (Complex.log (a + (b * (Complex.tanh (c + (d * x)))))) x := by
  have h := rubiExtension03_05TanhLogExponentialBase_holds_complex a b c d x hd hB hp hU hu hv
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05TanhLogExponentialWeight_translated_real
    (a b c d e f x : ℝ) (j : ℕ) (hf : f ≠ 0) (I1 : ℝ → ℝ) (I2 : ℝ → ℝ) (hB : a-b ≠ 0)
    (hu : -(a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1)
    (hI1 : HasDerivAt I1 (((e + ((f : ℝ) * x)) ^ j) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((((-1 : ℝ) * (a + b)) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * x)))) * ((a + ((-1 : ℝ) * b)))⁻¹))))) x)
    (hI2 : HasDerivAt I2 (((e + ((f : ℝ) * x)) ^ j) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((-1 : ℝ) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * x)))))))) x) :
    HasDerivAt (fun t => ((((((e + ((f : ℝ) * t)) ^ (j+1)) * (((f : ℝ) * (((j : ℝ) + (0)) + (1 : ℝ))))⁻¹) * (((Real.log (a + (b * (Real.tanh (c + (d * t)))))) + ((-1 : ℝ) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((((-1 : ℝ) * (a + b)) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))) * ((a + ((-1 : ℝ) * b)))⁻¹)))))) + (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((-1 : ℝ) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t))))))))) + (I1 t)) + ((-1 : ℝ) * (I2 t))))
      (((e + ((f : ℝ) * x)) ^ j) * (Real.log (a + (b * (Real.tanh (c + (d * x))))))) x := by
  have h := rubiExtension03_05TanhLogExponentialWeight_holds_real a b c d e f x j hf I1 I2 hB hu (by linarith [Real.exp_pos (2*c+2*d*x)])
    (by convert hI1 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
    (by convert hI2 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05TanhLogExponentialWeight_translated_complex
    (a b c d e f x : ℂ) (j : ℕ) (hf : f ≠ 0) (I1 : ℂ → ℂ) (I2 : ℂ → ℂ) (hB : a-b ≠ 0)
    (hp : Complex.cosh (c+d*x) ≠ 0)
    (hU : a+b*Complex.tanh (c+d*x) ∈ Complex.slitPlane)
    (hu : -(a+b)*Complex.exp (2*c+2*d*x)/(a-b) ∈ Heads.polyLogPlane) (hv : -Complex.exp (2*c+2*d*x) ∈ Heads.polyLogPlane)
    (hI1 : HasDerivAt I1 (((e + ((f : ℂ) * x)) ^ j) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((((-1 : ℂ) * (a + b)) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * x)))) * ((a + ((-1 : ℂ) * b)))⁻¹))))) x)
    (hI2 : HasDerivAt I2 (((e + ((f : ℂ) * x)) ^ j) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * x)))))))) x) :
    HasDerivAt (fun t => ((((((e + ((f : ℂ) * t)) ^ (j+1)) * (((f : ℂ) * (((j : ℂ) + (0)) + (1 : ℂ))))⁻¹) * (((Complex.log (a + (b * (Complex.tanh (c + (d * t)))))) + ((-1 : ℂ) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((((-1 : ℂ) * (a + b)) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))) * ((a + ((-1 : ℂ) * b)))⁻¹)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t))))))))) + (I1 t)) + ((-1 : ℂ) * (I2 t))))
      (((e + ((f : ℂ) * x)) ^ j) * (Complex.log (a + (b * (Complex.tanh (c + (d * x))))))) x := by
  have h := rubiExtension03_05TanhLogExponentialWeight_holds_complex a b c d e f x j hf I1 I2 hB hp hU hu hv
    (by convert hI1 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
    (by convert hI2 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05CothLogMonomialNumerator_translated_real
    (a b c d x : ℝ) (hd : d ≠ 0) (h₀ : a = b) (hA : a+b ≠ 0)
    (_hU : 0 < a+b*RealFunctions.coth (c+d*x)) (hv : 1-Real.exp (2*(-c)+2*(-d)*x) ≠ 0) :
    HasDerivAt (fun t => ((t * ((Real.log (a + (b * (RealFunctions.coth (c + (d * t)))))) + ((Real.log (((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t))))) ^ (2 : ℕ))) * ((2 : ℝ))⁻¹))) + ((-1 : ℝ) * (((Heads.realPolyLog (2 : ℝ) ((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t)))))) + ((Real.log (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t)))) * ((Real.log (((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * ((-1 : ℝ) * c)) + (((2 : ℝ) * ((-1 : ℝ) * d)) * t))))) ^ (2 : ℕ))) * ((2 : ℝ))⁻¹))) * (((2 : ℝ) * ((-1 : ℝ) * d)))⁻¹))))
      (Real.log (a + (b * (RealFunctions.coth (c + (d * x)))))) x := by
  have h := rubiExtension03_05CothLogMonomialNumerator_holds_real a b c d x hd h₀ hA hv
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring

theorem rubiExtension03_05CothLogMonomialNumerator_translated_complex
    (a b c d x : ℂ) (hd : d ≠ 0) (h₀ : a = b) (hA : a+b ≠ 0)
    (hU : a+b*ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane)
    (hv : (1-Complex.exp (2*(-c)+2*(-d)*x))^2 ∈ Complex.slitPlane) (hv₀ : Complex.exp (2*(-c)+2*(-d)*x) ∈ Complex.slitPlane) :
    HasDerivAt (fun t => ((t * ((Complex.log (a + (b * (ComplexFunctions.coth (c + (d * t)))))) + ((Complex.log (((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t))))) ^ (2 : ℕ))) * ((2 : ℂ))⁻¹))) + ((-1 : ℂ) * (((Heads.complexPolyLog (2 : ℂ) ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t)))))) + ((Complex.log (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t)))) * ((Complex.log (((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * ((-1 : ℂ) * c)) + (((2 : ℂ) * ((-1 : ℂ) * d)) * t))))) ^ (2 : ℕ))) * ((2 : ℂ))⁻¹))) * (((2 : ℂ) * ((-1 : ℂ) * d)))⁻¹))))
      (Complex.log (a + (b * (ComplexFunctions.coth (c + (d * x)))))) x := by
  have h := rubiExtension03_05CothLogMonomialNumerator_holds_complex a b c d x hd h₀ hA hv hv₀ hU
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring

theorem rubiExtension03_05CothLogComplementDenominator_translated_real
    (a b c d x : ℝ) (hd : d ≠ 0) (hB : a-b ≠ 0) (hSign : (a+b)/(a-b) ≤ 0)
    (hU : 0 < a+b*RealFunctions.coth (c+d*x)) (hv : 1-Real.exp (2*c+2*d*x) ≠ 0)  :
    HasDerivAt (fun t => ((t * (((Real.log (a + (b * (RealFunctions.coth (c + (d * t)))))) + ((-1 : ℝ) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * (((a + b) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))) * ((a + ((-1 : ℝ) * b)))⁻¹)))))) + ((Real.log (((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t))))) ^ (2 : ℕ))) * ((2 : ℝ))⁻¹))) + ((-1 : ℝ) * ((((Heads.realPolyLog (2 : ℝ) (((a + b) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))) * ((a + ((-1 : ℝ) * b)))⁻¹)) + (Heads.realPolyLog (2 : ℝ) ((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t))))))) + ((Real.log (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))) * ((Real.log (((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t))))) ^ (2 : ℕ))) * ((2 : ℝ))⁻¹))) * (((2 : ℝ) * d))⁻¹))))
      (Real.log (a + (b * (RealFunctions.coth (c + (d * x)))))) x := by
  have hletter : (a+b)*Real.exp (2*c+2*d*x)/(a-b) = ((a+b)/(a-b))*Real.exp (2*c+2*d*x) := by ring
  have huz : (a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1 := by
    rw [hletter]
    exact (mul_nonpos_of_nonpos_of_nonneg hSign (Real.exp_pos _).le).trans_lt zero_lt_one
  have h := rubiExtension03_05CothLogComplementDenominator_holds_real a b c d x hd hB hv huz
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring

theorem rubiExtension03_05CothLogComplementDenominator_translated_complex
    (a b c d x : ℂ) (hd : d ≠ 0) (hB : a-b ≠ 0) (_hSign : ∃ q : ℝ, q ≤ 0 ∧ (a+b)/(a-b) = q)
    (hU : a+b*ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane) (hv : (1-Complex.exp (2*c+2*d*x))^2 ∈ Complex.slitPlane) (hv₀ : Complex.exp (2*c+2*d*x) ∈ Complex.slitPlane) (hu : (a+b)*Complex.exp (2*c+2*d*x)/(a-b) ∈ Heads.polyLogPlane) :
    HasDerivAt (fun t => ((t * (((Complex.log (a + (b * (ComplexFunctions.coth (c + (d * t)))))) + ((-1 : ℂ) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (((a + b) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))) * ((a + ((-1 : ℂ) * b)))⁻¹)))))) + ((Complex.log (((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t))))) ^ (2 : ℕ))) * ((2 : ℂ))⁻¹))) + ((-1 : ℂ) * ((((Heads.complexPolyLog (2 : ℂ) (((a + b) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))) * ((a + ((-1 : ℂ) * b)))⁻¹)) + (Heads.complexPolyLog (2 : ℂ) ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t))))))) + ((Complex.log (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))) * ((Complex.log (((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t))))) ^ (2 : ℕ))) * ((2 : ℂ))⁻¹))) * (((2 : ℂ) * d))⁻¹))))
      (Complex.log (a + (b * (ComplexFunctions.coth (c + (d * x)))))) x := by
  have h := rubiExtension03_05CothLogComplementDenominator_holds_complex a b c d x hd hB hv hv₀ hU hu
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring

theorem rubiExtension03_05CothLogComplementBoth_translated_real
    (a b c d x : ℝ) (hd : d ≠ 0) (hB : a-b ≠ 0) (hSign : 0 < (a+b)/(a-b))
    (hU : 0 < a+b*RealFunctions.coth (c+d*x)) (hv : 1-Real.exp (2*c+2*d*x) ≠ 0) (hu : 1-(a+b)*Real.exp (2*c+2*d*x)/(a-b) ≠ 0) :
    HasDerivAt (fun t => ((t * (((Real.log (a + (b * (RealFunctions.coth (c + (d * t)))))) + ((-1 : ℝ) * ((Real.log (((1 : ℝ) + ((-1 : ℝ) * (((a + b) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))) * ((a + ((-1 : ℝ) * b)))⁻¹))) ^ (2 : ℕ))) * ((2 : ℝ))⁻¹))) + ((Real.log (((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t))))) ^ (2 : ℕ))) * ((2 : ℝ))⁻¹))) + (((((Heads.realPolyLog (2 : ℝ) ((1 : ℝ) + ((-1 : ℝ) * (((a + b) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))) * ((a + ((-1 : ℝ) * b)))⁻¹)))) + ((Real.log (((a + b) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))) * ((a + ((-1 : ℝ) * b)))⁻¹)) * ((Real.log (((1 : ℝ) + ((-1 : ℝ) * (((a + b) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))) * ((a + ((-1 : ℝ) * b)))⁻¹))) ^ (2 : ℕ))) * ((2 : ℝ))⁻¹))) + ((-1 : ℝ) * (Heads.realPolyLog (2 : ℝ) ((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))))))) + ((-1 : ℝ) * ((Real.log (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))) * ((Real.log (((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t))))) ^ (2 : ℕ))) * ((2 : ℝ))⁻¹)))) * (((2 : ℝ) * d))⁻¹)))
      (Real.log (a + (b * (RealFunctions.coth (c + (d * x)))))) x := by
  have hletter : (a+b)*Real.exp (2*c+2*d*x)/(a-b) = ((a+b)/(a-b))*Real.exp (2*c+2*d*x) := by ring
  have huz : (a+b)*Real.exp (2*c+2*d*x)/(a-b) > 0 := by
    rw [hletter]
    exact mul_pos hSign (Real.exp_pos _)
  have h := rubiExtension03_05CothLogComplementBoth_holds_real a b c d x hd hB hv huz hu
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring

theorem rubiExtension03_05CothLogComplementBoth_translated_complex
    (a b c d x : ℂ) (hd : d ≠ 0) (hB : a-b ≠ 0) (_hSign : ∃ q : ℝ, 0 < q ∧ (a+b)/(a-b) = q)
    (hU : a+b*ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane) (hv : (1-Complex.exp (2*c+2*d*x))^2 ∈ Complex.slitPlane) (hv₀ : Complex.exp (2*c+2*d*x) ∈ Complex.slitPlane) (hu : (a+b)*Complex.exp (2*c+2*d*x)/(a-b) ∈ Complex.slitPlane) (hu₁ : (1-(a+b)*Complex.exp (2*c+2*d*x)/(a-b))^2 ∈ Complex.slitPlane) :
    HasDerivAt (fun t => ((t * (((Complex.log (a + (b * (ComplexFunctions.coth (c + (d * t)))))) + ((-1 : ℂ) * ((Complex.log (((1 : ℂ) + ((-1 : ℂ) * (((a + b) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))) * ((a + ((-1 : ℂ) * b)))⁻¹))) ^ (2 : ℕ))) * ((2 : ℂ))⁻¹))) + ((Complex.log (((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t))))) ^ (2 : ℕ))) * ((2 : ℂ))⁻¹))) + (((((Heads.complexPolyLog (2 : ℂ) ((1 : ℂ) + ((-1 : ℂ) * (((a + b) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))) * ((a + ((-1 : ℂ) * b)))⁻¹)))) + ((Complex.log (((a + b) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))) * ((a + ((-1 : ℂ) * b)))⁻¹)) * ((Complex.log (((1 : ℂ) + ((-1 : ℂ) * (((a + b) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))) * ((a + ((-1 : ℂ) * b)))⁻¹))) ^ (2 : ℕ))) * ((2 : ℂ))⁻¹))) + ((-1 : ℂ) * (Heads.complexPolyLog (2 : ℂ) ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))))))) + ((-1 : ℂ) * ((Complex.log (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))) * ((Complex.log (((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t))))) ^ (2 : ℕ))) * ((2 : ℂ))⁻¹)))) * (((2 : ℂ) * d))⁻¹)))
      (Complex.log (a + (b * (ComplexFunctions.coth (c + (d * x)))))) x := by
  have h := rubiExtension03_05CothLogComplementBoth_holds_complex a b c d x hd hB hv hv₀ hU hu hu₁
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring

theorem rubiExtension03_05CothLogExponentialBase_translated_real
    (a b c d x : ℝ) (hd : d ≠ 0) (hB : a-b ≠ 0)
    (hu : (a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1) (hv : Real.exp (2*c+2*d*x) < 1) :
    HasDerivAt (fun t => ((t * (((Real.log (a + (b * (RealFunctions.coth (c + (d * t)))))) + ((-1 : ℝ) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * (((a + b) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))) * ((a + ((-1 : ℝ) * b)))⁻¹)))))) + (Real.log ((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))))))) + ((-1 : ℝ) * (((Heads.realPolyLog (2 : ℝ) (((a + b) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))) * ((a + ((-1 : ℝ) * b)))⁻¹)) + ((-1 : ℝ) * (Heads.realPolyLog (2 : ℝ) (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))))) * (((2 : ℝ) * d))⁻¹))))
      (Real.log (a + (b * (RealFunctions.coth (c + (d * x)))))) x := by
  have h := rubiExtension03_05CothLogExponentialBase_holds_real a b c d x hd hB hu hv
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05CothLogExponentialBase_translated_complex
    (a b c d x : ℂ) (hd : d ≠ 0) (hB : a-b ≠ 0)
    (hp : Complex.sinh (c+d*x) ≠ 0)
    (hU : a+b*ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane)
    (hu : (a+b)*Complex.exp (2*c+2*d*x)/(a-b) ∈ Heads.polyLogPlane) (hv : Complex.exp (2*c+2*d*x) ∈ Heads.polyLogPlane) :
    HasDerivAt (fun t => ((t * (((Complex.log (a + (b * (ComplexFunctions.coth (c + (d * t)))))) + ((-1 : ℂ) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (((a + b) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))) * ((a + ((-1 : ℂ) * b)))⁻¹)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))))))) + ((-1 : ℂ) * (((Heads.complexPolyLog (2 : ℂ) (((a + b) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))) * ((a + ((-1 : ℂ) * b)))⁻¹)) + ((-1 : ℂ) * (Heads.complexPolyLog (2 : ℂ) (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))))) * (((2 : ℂ) * d))⁻¹))))
      (Complex.log (a + (b * (ComplexFunctions.coth (c + (d * x)))))) x := by
  have h := rubiExtension03_05CothLogExponentialBase_holds_complex a b c d x hd hB hp hU hu hv
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05CothLogExponentialWeight_translated_real
    (a b c d e f x : ℝ) (j : ℕ) (hf : f ≠ 0) (I1 : ℝ → ℝ) (I2 : ℝ → ℝ) (hB : a-b ≠ 0)
    (hu : (a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1) (hv : Real.exp (2*c+2*d*x) < 1)
    (hI1 : HasDerivAt I1 (((e + ((f : ℝ) * x)) ^ j) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * (((a + b) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * x)))) * ((a + ((-1 : ℝ) * b)))⁻¹))))) x)
    (hI2 : HasDerivAt I2 (((e + ((f : ℝ) * x)) ^ j) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * x))))))) x) :
    HasDerivAt (fun t => ((((((e + ((f : ℝ) * t)) ^ (j+1)) * (((f : ℝ) * (((j : ℝ) + (0)) + (1 : ℝ))))⁻¹) * (((Real.log (a + (b * (RealFunctions.coth (c + (d * t)))))) + ((-1 : ℝ) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * (((a + b) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))) * ((a + ((-1 : ℝ) * b)))⁻¹)))))) + (Real.log ((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((2 : ℝ) * c) + (((2 : ℝ) * d) * t)))))))) + (I1 t)) + ((-1 : ℝ) * (I2 t))))
      (((e + ((f : ℝ) * x)) ^ j) * (Real.log (a + (b * (RealFunctions.coth (c + (d * x))))))) x := by
  have h := rubiExtension03_05CothLogExponentialWeight_holds_real a b c d e f x j hf I1 I2 hB hu hv
    (by convert hI1 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
    (by convert hI2 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05CothLogExponentialWeight_translated_complex
    (a b c d e f x : ℂ) (j : ℕ) (hf : f ≠ 0) (I1 : ℂ → ℂ) (I2 : ℂ → ℂ) (hB : a-b ≠ 0)
    (hp : Complex.sinh (c+d*x) ≠ 0)
    (hU : a+b*ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane)
    (hu : (a+b)*Complex.exp (2*c+2*d*x)/(a-b) ∈ Heads.polyLogPlane) (hv : Complex.exp (2*c+2*d*x) ∈ Heads.polyLogPlane)
    (hI1 : HasDerivAt I1 (((e + ((f : ℂ) * x)) ^ j) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (((a + b) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * x)))) * ((a + ((-1 : ℂ) * b)))⁻¹))))) x)
    (hI2 : HasDerivAt I2 (((e + ((f : ℂ) * x)) ^ j) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * x))))))) x) :
    HasDerivAt (fun t => ((((((e + ((f : ℂ) * t)) ^ (j+1)) * (((f : ℂ) * (((j : ℂ) + (0)) + (1 : ℂ))))⁻¹) * (((Complex.log (a + (b * (ComplexFunctions.coth (c + (d * t)))))) + ((-1 : ℂ) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (((a + b) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))) * ((a + ((-1 : ℂ) * b)))⁻¹)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((2 : ℂ) * c) + (((2 : ℂ) * d) * t)))))))) + (I1 t)) + ((-1 : ℂ) * (I2 t))))
      (((e + ((f : ℂ) * x)) ^ j) * (Complex.log (a + (b * (ComplexFunctions.coth (c + (d * x))))))) x := by
  have h := rubiExtension03_05CothLogExponentialWeight_holds_complex a b c d e f x j hf I1 I2 hB hp hU hu hv
    (by convert hI1 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
    (by convert hI2 using 1 <;> simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp)
  convert h using 1
  funext t
  simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05TanLogMonomialBase_translated_complex
    (a b c d x : ℂ) (hd : d ≠ 0) (h₀ : a+b*Complex.I = 0) (hB : a-b*Complex.I ≠ 0)
    (hp : Complex.cos (c+d*x) ≠ 0) (hU : a+b*Complex.tan (c+d*x) ∈ Complex.slitPlane)
    (hv : -Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*x) ∈ Heads.polyLogPlane) :
    HasDerivAt (fun t => ((t * ((Complex.log (a + (b * (Complex.tan (c + (d * t)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * c)) + ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * d)) * t))))))))) + ((Heads.complexPolyLog (2 : ℂ) ((-1 : ℂ) * (Complex.exp ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * c)) + ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * d)) * t))))) * ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * d)))⁻¹)))
      (Complex.log (a + (b * (Complex.tan (c + (d * x)))))) x := by
  have h := rubiExtension03_05TanLogMonomialBase_holds_complex a b c d x hd h₀ hB hp hU hv
  convert h using 1
  funext t
  simp only [sub_neg_eq_add, div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05TanLogMonomialWeight_translated_complex
    (a b c d e f x : ℂ) (j : ℕ) (hf : f ≠ 0) (I1 : ℂ → ℂ) (h₀ : a+b*Complex.I = 0) (hB : a-b*Complex.I ≠ 0)
    (hp : Complex.cos (c+d*x) ≠ 0) (hU : a+b*Complex.tan (c+d*x) ∈ Complex.slitPlane)
    (hv : -Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*x) ∈ Heads.polyLogPlane)
    (hI1 : HasDerivAt I1 (((e + ((f : ℂ) * x)) ^ j) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * c)) + ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * d)) * x)))))))) x) :
    HasDerivAt (fun t => (((((e + ((f : ℂ) * t)) ^ (j+1)) * (((f : ℂ) * (((j : ℂ) + (0)) + (1 : ℂ))))⁻¹) * ((Complex.log (a + (b * (Complex.tan (c + (d * t)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * c)) + ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * d)) * t))))))))) + ((-1 : ℂ) * (I1 t))))
      (((e + ((f : ℂ) * x)) ^ j) * (Complex.log (a + (b * (Complex.tan (c + (d * x))))))) x := by
  have h := rubiExtension03_05TanLogMonomialWeight_holds_complex a b c d e f x j hf I1 h₀ hB hp hU hv
    (by convert hI1 using 1 <;> simp only [sub_neg_eq_add] <;> ring_nf <;> simp)
  convert h using 1
  funext t
  simp only [sub_neg_eq_add, div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05CotLogMonomialBase_translated_complex
    (a b c d x : ℂ) (hd : d ≠ 0) (h₀ : a-b*Complex.I = 0) (hB : a+b*Complex.I ≠ 0)
    (hp : Complex.sin (c+d*x) ≠ 0) (hU : a+b*Complex.cot (c+d*x) ∈ Complex.slitPlane)
    (hv : Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*x) ∈ Heads.polyLogPlane) :
    HasDerivAt (fun t => ((t * ((Complex.log (a + (b * (Complex.cot (c + (d * t)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * c)) + ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * d)) * t)))))))) + ((Heads.complexPolyLog (2 : ℂ) (Complex.exp ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * c)) + ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * d)) * t)))) * ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * d)))⁻¹)))
      (Complex.log (a + (b * (Complex.cot (c + (d * x)))))) x := by
  have h := rubiExtension03_05CotLogMonomialBase_holds_complex a b c d x hd h₀ hB hp hU hv
  convert h using 1
  funext t
  simp only [sub_neg_eq_add, div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

theorem rubiExtension03_05CotLogMonomialWeight_translated_complex
    (a b c d e f x : ℂ) (j : ℕ) (hf : f ≠ 0) (I1 : ℂ → ℂ) (h₀ : a-b*Complex.I = 0) (hB : a+b*Complex.I ≠ 0)
    (hp : Complex.sin (c+d*x) ≠ 0) (hU : a+b*Complex.cot (c+d*x) ∈ Complex.slitPlane)
    (hv : Complex.exp (2*Complex.I*(-c)+2*Complex.I*(-d)*x) ∈ Heads.polyLogPlane)
    (hI1 : HasDerivAt I1 (((e + ((f : ℂ) * x)) ^ j) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * c)) + ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * d)) * x))))))) x) :
    HasDerivAt (fun t => (((((e + ((f : ℂ) * t)) ^ (j+1)) * (((f : ℂ) * (((j : ℂ) + (0)) + (1 : ℂ))))⁻¹) * ((Complex.log (a + (b * (Complex.cot (c + (d * t)))))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * c)) + ((((2 : ℂ) * Complex.I) * ((-1 : ℂ) * d)) * t)))))))) + ((-1 : ℂ) * (I1 t))))
      (((e + ((f : ℂ) * x)) ^ j) * (Complex.log (a + (b * (Complex.cot (c + (d * x))))))) x := by
  have h := rubiExtension03_05CotLogMonomialWeight_holds_complex a b c d e f x j hf I1 h₀ hB hp hU hv
    (by convert hI1 using 1 <;> simp only [sub_neg_eq_add] <;> ring_nf <;> simp)
  convert h using 1
  funext t
  simp only [sub_neg_eq_add, div_eq_mul_inv, sub_eq_add_neg, neg_mul, one_mul] <;> ring_nf <;> simp

end OSR.RubiExtension.Logarithms
