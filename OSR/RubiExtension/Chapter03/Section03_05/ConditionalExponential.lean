module

public import OSR.RubiExtension.Chapter03.Section03_05.ExponentialLetterCoverage
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialLogKernel
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialMobiusLog

@[expose] public noncomputable section

/-! # Written complex exponential logarithm result charts -/

namespace OSR.RubiExtension.Logarithms

open Complex

inductive ExpLogHead where
  | tan | cot | tanh | coth

def expLogFunction : ExpLogHead → ℂ → ℂ
  | .tan => Complex.tan
  | .cot => Complex.cot
  | .tanh => Complex.tanh
  | .coth => ComplexFunctions.coth

def expLogPoleFactor : ExpLogHead → ℂ → ℂ
  | .tan => Complex.cos
  | .cot => Complex.sin
  | .tanh => Complex.cosh
  | .coth => Complex.sinh

def expLogScale : ExpLogHead → ℂ
  | .tan => -I
  | .cot => I
  | _ => 1

def expLogSign : ExpLogHead → ℂ
  | .cot | .coth => -1
  | _ => 1

def expLogFrequency : ExpLogHead → ℂ
  | .tan | .cot => 2*I
  | _ => 2

def expLogExp (F : ExpLogHead) (c d t : ℂ) : ℂ :=
  exp (expLogFrequency F*c + expLogFrequency F*d*t)

private theorem expLogRatio {F : ExpLogHead} {c d x : ℂ}
    (hp : expLogPoleFactor F (c+d*x) ≠ 0) :
    OSR.Toolkit.ExponentialRatioInArctanByParts (fun t => expLogFunction F (c+d*t))
      (expLogExp F c d) (expLogScale F) (expLogSign F) (expLogFrequency F*d) x := by
  cases F
  · exact OSR.Toolkit.ExponentialRatioInArctanByParts.tan hp
  · exact OSR.Toolkit.ExponentialRatioInArctanByParts.cot hp
  · exact OSR.Toolkit.ExponentialRatioInArctanByParts.tanh hp
  · exact OSR.Toolkit.ExponentialRatioInArctanByParts.coth hp

def expLogFirst (F : ExpLogHead) (a b c d t : ℂ) : ℂ :=
  (-(a+b*expLogScale F)/(expLogSign F*(a-b*expLogScale F)))*expLogExp F c d t

def expLogSecond (F : ExpLogHead) (c d t : ℂ) : ℂ :=
  (-(expLogSign F)⁻¹)*expLogExp F c d t

theorem expLogSecond_ne_zero (F : ExpLogHead) (c d t : ℂ) : expLogSecond F c d t ≠ 0 := by
  apply mul_ne_zero _ (exp_ne_zero _)
  cases F <;> simp [expLogSign]

def expLogSource (F : ExpLogHead) (a b c d t : ℂ) : ℂ :=
  a+b*expLogFunction F (c+d*t)

def conditionalExpBaseStatement (F : ExpLogHead) (left right : Bool) : Prop :=
  ∀ (a b c d x : ℂ), d ≠ 0 → a-b*expLogScale F ≠ 0 →
  expLogPoleFactor F (c+d*x) ≠ 0 → expLogSource F a b c d x ∈ slitPlane →
  complexExpLetterChartDomain left (expLogFirst F a b c d x) →
  orientedExpLetter right (expLogSecond F c d x) ∈ Heads.polyLogPlane →
  let k := expLogFrequency F*d
  let u := fun t => orientedExpLetter left (expLogFirst F a b c d t)
  let v := fun t => orientedExpLetter right (expLogSecond F c d t)
  let ν := expLetterSlopeShift left k-expLetterSlopeShift right k
  HasDerivAt (fun t => t*(log (expLogSource F a b c d t)-log (1-u t)+log (1-v t))-
    ν*t^2/2-Heads.complexPolyLog 2 (u t)/expLetterRate left k+
    Heads.complexPolyLog 2 (v t)/expLetterRate right k) (log (expLogSource F a b c d x)) x

theorem conditionalExpBase_holds (F : ExpLogHead) (left right : Bool) : conditionalExpBaseStatement F left right := by
  intro a b c d x hd hb hp hu h₁ h₂
  have hk : expLogFrequency F*d ≠ 0 := by
    apply mul_ne_zero _ hd
    cases F <;> simp [expLogFrequency, I_ne_zero]
  exact exp_base_conditional_complex (expLogRatio hp) hk hb hu left right h₁ ⟨fun _ => expLogSecond_ne_zero F c d x, h₂⟩

def expLogWeight (e f : ℂ) (m : ℕ) (t : ℂ) : ℂ := (e+f*t)^(m+1)/(f*((m : ℂ)+1))

def expLogWeightPrimitive (e f : ℂ) (m : ℕ) (t : ℂ) : ℂ := expLogWeight e f (m+1) t/(f*((m : ℂ)+1))

def conditionalExpWeightStatement (F : ExpLogHead) (left right : Bool) : Prop :=
  ∀ (a b c d e f x : ℂ) (m : ℕ) (N₁ N₂ : ℂ → ℂ),
  0 < m → f ≠ 0 → a-b*expLogScale F ≠ 0 → expLogPoleFactor F (c+d*x) ≠ 0 →
  expLogSource F a b c d x ∈ slitPlane →
  complexExpLetterChartDomain left (expLogFirst F a b c d x) →
  orientedExpLetter right (expLogSecond F c d x) ∈ Heads.polyLogPlane →
  let k := expLogFrequency F*d
  let u := fun t => orientedExpLetter left (expLogFirst F a b c d t)
  let v := fun t => orientedExpLetter right (expLogSecond F c d t)
  let ν := expLetterSlopeShift left k-expLetterSlopeShift right k
  let L := fun t => log (expLogSource F a b c d t)
  HasDerivAt N₁ ((e+f*x)^m*log (1-u x)) x → HasDerivAt N₂ ((e+f*x)^m*log (1-v x)) x →
  HasDerivAt (fun t => expLogWeight e f m t*(L t-log (1-u t)+log (1-v t))-
    ν*expLogWeightPrimitive e f m t+N₁ t-N₂ t) ((e+f*x)^m*L x) x

theorem conditionalExpWeight_holds (F : ExpLogHead) (left right : Bool) : conditionalExpWeightStatement F left right := by
  intro a b c d e f x m N₁ N₂ _hm hf hb hp hu h₁ h₂ k u v ν L hN₁ hN₂
  exact exp_weighted_conditional_complex (expLogRatio hp) hb hu left right
    (affine_nat_primitive e f x m hf) ((affine_nat_primitive e f x (m+1) hf).div_const _)
    h₁ ⟨fun _ => expLogSecond_ne_zero F c d x, h₂⟩ hN₁ hN₂

/-- The two independent direct/reciprocal tests cover every regular source
with nonzero constant numerator coefficient. -/
theorem conditionalExpChart_cover {F : ExpLogHead} {a b c d x : ℂ}
    (hb : a-b*expLogScale F ≠ 0) (hp : expLogPoleFactor F (c+d*x) ≠ 0)
    (hu : expLogSource F a b c d x ∈ slitPlane) :
    ∃ left right, complexExpLetterChartDomain left (expLogFirst F a b c d x) ∧
      complexExpLetterChartDomain right (expLogSecond F c d x) := by
  have R := expLogRatio hp
  have hs : expLogSign F ≠ 0 := fun h => by simpa [h] using R.sq
  have h₂ : 1-expLogSecond F c d x = (expLogExp F c d x+expLogSign F)/expLogSign F := by
    dsimp [expLogSecond]
    field_simp [hs]
    ring
  have hn₂ : expLogSecond F c d x ≠ 1 := by
    intro he
    exact (div_ne_zero R.ne hs) (by rw [← h₂, he, sub_self])
  have hn₁ : expLogFirst F a b c d x ≠ 1 := by
    intro he
    have eqU : expLogSource F a b c d x =
        (a-b*expLogScale F)*(1-expLogFirst F a b c d x)/(1-expLogSecond F c d x) := by
      unfold expLogSource
      rw [R.eq]
      exact affine_exp_ratio_eq R.ne hs hb
    exact slitPlane_ne_zero hu (by rw [eqU, he, sub_self, mul_zero, zero_div])
  have h₁ := complexExpLetterChartDomain_cover hn₁
  have h₂ := complexExpLetterChartDomain_cover hn₂
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact ⟨false, false, h₁, h₂⟩
  · exact ⟨false, true, h₁, h₂⟩
  · exact ⟨true, false, h₁, h₂⟩
  · exact ⟨true, true, h₁, h₂⟩

theorem rubiExtension03_05TanLogExponentialBase_result_holds_complex : conditionalExpBaseStatement .tan false false :=
  conditionalExpBase_holds .tan false false

theorem rubiExtension03_05TanLogExponentialBaseChartDR_result_holds_complex : conditionalExpBaseStatement .tan false true :=
  conditionalExpBase_holds .tan false true

theorem rubiExtension03_05TanLogExponentialBaseChartRD_result_holds_complex : conditionalExpBaseStatement .tan true false :=
  conditionalExpBase_holds .tan true false

theorem rubiExtension03_05TanLogExponentialBaseChartRR_result_holds_complex : conditionalExpBaseStatement .tan true true :=
  conditionalExpBase_holds .tan true true

theorem rubiExtension03_05TanLogExponentialWeight_result_holds_complex : conditionalExpWeightStatement .tan false false :=
  conditionalExpWeight_holds .tan false false

theorem rubiExtension03_05TanLogExponentialWeightChartDR_result_holds_complex : conditionalExpWeightStatement .tan false true :=
  conditionalExpWeight_holds .tan false true

theorem rubiExtension03_05TanLogExponentialWeightChartRD_result_holds_complex : conditionalExpWeightStatement .tan true false :=
  conditionalExpWeight_holds .tan true false

theorem rubiExtension03_05TanLogExponentialWeightChartRR_result_holds_complex : conditionalExpWeightStatement .tan true true :=
  conditionalExpWeight_holds .tan true true

theorem rubiExtension03_05CotLogExponentialBase_result_holds_complex : conditionalExpBaseStatement .cot false false :=
  conditionalExpBase_holds .cot false false

theorem rubiExtension03_05CotLogExponentialBaseChartDR_result_holds_complex : conditionalExpBaseStatement .cot false true :=
  conditionalExpBase_holds .cot false true

theorem rubiExtension03_05CotLogExponentialBaseChartRD_result_holds_complex : conditionalExpBaseStatement .cot true false :=
  conditionalExpBase_holds .cot true false

theorem rubiExtension03_05CotLogExponentialBaseChartRR_result_holds_complex : conditionalExpBaseStatement .cot true true :=
  conditionalExpBase_holds .cot true true

theorem rubiExtension03_05CotLogExponentialWeight_result_holds_complex : conditionalExpWeightStatement .cot false false :=
  conditionalExpWeight_holds .cot false false

theorem rubiExtension03_05CotLogExponentialWeightChartDR_result_holds_complex : conditionalExpWeightStatement .cot false true :=
  conditionalExpWeight_holds .cot false true

theorem rubiExtension03_05CotLogExponentialWeightChartRD_result_holds_complex : conditionalExpWeightStatement .cot true false :=
  conditionalExpWeight_holds .cot true false

theorem rubiExtension03_05CotLogExponentialWeightChartRR_result_holds_complex : conditionalExpWeightStatement .cot true true :=
  conditionalExpWeight_holds .cot true true

theorem rubiExtension03_05TanhLogExponentialBase_result_holds_complex : conditionalExpBaseStatement .tanh false false :=
  conditionalExpBase_holds .tanh false false

theorem rubiExtension03_05TanhLogExponentialBaseChartDR_result_holds_complex : conditionalExpBaseStatement .tanh false true :=
  conditionalExpBase_holds .tanh false true

theorem rubiExtension03_05TanhLogExponentialBaseChartRD_result_holds_complex : conditionalExpBaseStatement .tanh true false :=
  conditionalExpBase_holds .tanh true false

theorem rubiExtension03_05TanhLogExponentialBaseChartRR_result_holds_complex : conditionalExpBaseStatement .tanh true true :=
  conditionalExpBase_holds .tanh true true

theorem rubiExtension03_05TanhLogExponentialWeight_result_holds_complex : conditionalExpWeightStatement .tanh false false :=
  conditionalExpWeight_holds .tanh false false

theorem rubiExtension03_05TanhLogExponentialWeightChartDR_result_holds_complex : conditionalExpWeightStatement .tanh false true :=
  conditionalExpWeight_holds .tanh false true

theorem rubiExtension03_05TanhLogExponentialWeightChartRD_result_holds_complex : conditionalExpWeightStatement .tanh true false :=
  conditionalExpWeight_holds .tanh true false

theorem rubiExtension03_05TanhLogExponentialWeightChartRR_result_holds_complex : conditionalExpWeightStatement .tanh true true :=
  conditionalExpWeight_holds .tanh true true

theorem rubiExtension03_05CothLogExponentialBase_result_holds_complex : conditionalExpBaseStatement .coth false false :=
  conditionalExpBase_holds .coth false false

theorem rubiExtension03_05CothLogExponentialBaseChartDR_result_holds_complex : conditionalExpBaseStatement .coth false true :=
  conditionalExpBase_holds .coth false true

theorem rubiExtension03_05CothLogExponentialBaseChartRD_result_holds_complex : conditionalExpBaseStatement .coth true false :=
  conditionalExpBase_holds .coth true false

theorem rubiExtension03_05CothLogExponentialBaseChartRR_result_holds_complex : conditionalExpBaseStatement .coth true true :=
  conditionalExpBase_holds .coth true true

theorem rubiExtension03_05CothLogExponentialWeight_result_holds_complex : conditionalExpWeightStatement .coth false false :=
  conditionalExpWeight_holds .coth false false

theorem rubiExtension03_05CothLogExponentialWeightChartDR_result_holds_complex : conditionalExpWeightStatement .coth false true :=
  conditionalExpWeight_holds .coth false true

theorem rubiExtension03_05CothLogExponentialWeightChartRD_result_holds_complex : conditionalExpWeightStatement .coth true false :=
  conditionalExpWeight_holds .coth true false

theorem rubiExtension03_05CothLogExponentialWeightChartRR_result_holds_complex : conditionalExpWeightStatement .coth true true :=
  conditionalExpWeight_holds .coth true true

private theorem expLogSource_reflect (F : ExpLogHead) (a b c d t : ℂ) :
    expLogSource F a (-b) (-c) (-d) t = expLogSource F a b c d t := by
  have h : -c + -d*t = -(c+d*t) := by ring
  unfold expLogSource
  rw [h]
  cases F <;> simp only [expLogFunction, Complex.tan_neg, Complex.tanh_neg, Complex.cot,
    ComplexFunctions.coth, Complex.sin_neg, Complex.cos_neg, Complex.sinh_neg, Complex.cosh_neg,
    div_neg, neg_mul, mul_neg, neg_neg]

private theorem expLogPoleFactor_reflect {F : ExpLogHead} {c d x : ℂ}
    (h : expLogPoleFactor F (c+d*x) ≠ 0) : expLogPoleFactor F (-c+(-d)*x) ≠ 0 := by
  rw [show -c + -d*x = -(c+d*x) by ring]
  cases F <;> simpa only [expLogPoleFactor, Complex.cos_neg, Complex.sin_neg, Complex.cosh_neg,
    Complex.sinh_neg, neg_ne_zero] using h

private theorem expLog_reflect_nonzero {F : ExpLogHead} {a b c d x : ℂ}
    (hb : a-b*expLogScale F = 0) (hu : expLogSource F a b c d x ∈ slitPlane) :
    a-(-b)*expLogScale F ≠ 0 := by
  intro hn
  have ha : a = 0 := by linear_combination (hb+hn)/2
  have hscale : expLogScale F ≠ 0 := by cases F <;> simp [expLogScale, I_ne_zero]
  have hb0 : b = 0 := (mul_eq_zero.mp (show b*expLogScale F = 0 by linear_combination -hb+ha)).resolve_right hscale
  exact slitPlane_ne_zero hu (by simp [expLogSource,ha,hb0])

private theorem expLogFirst_reflect_zero {F : ExpLogHead} {a b c d : ℂ}
    (hb : a-b*expLogScale F = 0) (t : ℂ) : expLogFirst F a (-b) (-c) (-d) t = 0 := by
  have h : a+(-b)*expLogScale F = 0 := by linear_combination hb
  simp only [expLogFirst, h, neg_zero, zero_div, zero_mul]

def conditionalExpMonomialBaseStatement (F : ExpLogHead) (right : Bool) : Prop :=
  ∀ (a b c d x : ℂ), d ≠ 0 → a-b*expLogScale F = 0 →
  expLogPoleFactor F (c+d*x) ≠ 0 → expLogSource F a b c d x ∈ slitPlane →
  orientedExpLetter right (expLogSecond F (-c) (-d) x) ∈ Heads.polyLogPlane →
  let k := expLogFrequency F*(-d)
  let v := fun t => orientedExpLetter right (expLogSecond F (-c) (-d) t)
  HasDerivAt (fun t => t*(log (expLogSource F a b c d t)+log (1-v t))+
    expLetterSlopeShift right k*t^2/2+Heads.complexPolyLog 2 (v t)/expLetterRate right k)
    (log (expLogSource F a b c d x)) x

theorem conditionalExpMonomialBase_holds (F : ExpLogHead) (right : Bool) :
    conditionalExpMonomialBaseStatement F right := by
  intro a b c d x hd hb hp hu hv
  have h₁ : complexExpLetterChartDomain false (expLogFirst F a (-b) (-c) (-d) x) := by
    rw [expLogFirst_reflect_zero hb]
    exact ⟨by simp, .inr (by simp [orientedExpLetter])⟩
  have h := conditionalExpBase_holds F false right a (-b) (-c) (-d) x (neg_ne_zero.mpr hd)
    (expLog_reflect_nonzero hb hu) (expLogPoleFactor_reflect hp) (by rw [expLogSource_reflect]; exact hu) h₁ hv
  dsimp only at h ⊢
  convert h using 1
  · funext t
    simp only [expLogSource_reflect, expLogFirst_reflect_zero hb, orientedExpLetter, expLetterSlopeShift,
      Bool.false_eq_true, if_false, sub_zero, log_one, Heads.complexPolyLog_zero_right, zero_div]
    ring
  · rw [expLogSource_reflect]

def conditionalExpMonomialWeightStatement (F : ExpLogHead) (right : Bool) : Prop :=
  ∀ (a b c d e f x : ℂ) (m : ℕ) (N : ℂ → ℂ),
  0 < m → f ≠ 0 → a-b*expLogScale F = 0 → expLogPoleFactor F (c+d*x) ≠ 0 → expLogSource F a b c d x ∈ slitPlane →
  orientedExpLetter right (expLogSecond F (-c) (-d) x) ∈ Heads.polyLogPlane →
  let k := expLogFrequency F*(-d)
  let v := fun t => orientedExpLetter right (expLogSecond F (-c) (-d) t)
  let L := fun t => log (expLogSource F a b c d t)
  HasDerivAt N ((e+f*x)^m*log (1-v x)) x →
  HasDerivAt (fun t => expLogWeight e f m t*(L t+log (1-v t))+
    expLetterSlopeShift right k*expLogWeightPrimitive e f m t-N t) ((e+f*x)^m*L x) x

theorem conditionalExpMonomialWeight_holds (F : ExpLogHead) (right : Bool) :
    conditionalExpMonomialWeightStatement F right := by
  intro a b c d e f x m N hm hf hb hp hu hv k v L hN
  have h₁ : complexExpLetterChartDomain false (expLogFirst F a (-b) (-c) (-d) x) := by
    rw [expLogFirst_reflect_zero hb]
    exact ⟨by simp, .inr (by simp [orientedExpLetter])⟩
  have h := conditionalExpWeight_holds F false right a (-b) (-c) (-d) e f x m (fun _ => 0) N
    hm hf (expLog_reflect_nonzero hb hu) (expLogPoleFactor_reflect hp) (by rw [expLogSource_reflect]; exact hu) h₁ hv
    (by simpa [expLogFirst_reflect_zero hb, orientedExpLetter] using hasDerivAt_const x (0 : ℂ)) hN
  dsimp only at h
  convert h using 1
  · funext t
    simp only [expLogSource_reflect, expLogFirst_reflect_zero hb, orientedExpLetter, expLetterSlopeShift,
      Bool.false_eq_true, if_false, sub_zero, log_one, add_zero, L, v, k]
    ring
  · simp only [expLogSource_reflect, L]

/-- The constant-coefficient resonance leaves just one denominator letter. -/
theorem conditionalExpMonomialChart_cover {F : ExpLogHead} {a b c d x : ℂ}
    (hb : a-b*expLogScale F = 0) (hp : expLogPoleFactor F (c+d*x) ≠ 0)
    (hu : expLogSource F a b c d x ∈ slitPlane) :
    ∃ right : Bool, orientedExpLetter right (expLogSecond F (-c) (-d) x) ∈ Heads.polyLogPlane := by
  obtain ⟨_, right, _, h⟩ := conditionalExpChart_cover (expLog_reflect_nonzero hb hu)
    (expLogPoleFactor_reflect hp) (by rw [expLogSource_reflect]; exact hu)
  exact ⟨right, h.2⟩

theorem rubiExtension03_05TanLogExponentialMonomialBaseChartD_holds_complex : conditionalExpMonomialBaseStatement .tan false :=
  conditionalExpMonomialBase_holds .tan false

theorem rubiExtension03_05TanLogExponentialMonomialBaseChartR_holds_complex : conditionalExpMonomialBaseStatement .tan true :=
  conditionalExpMonomialBase_holds .tan true

theorem rubiExtension03_05TanLogExponentialMonomialWeightChartD_holds_complex : conditionalExpMonomialWeightStatement .tan false :=
  conditionalExpMonomialWeight_holds .tan false

theorem rubiExtension03_05TanLogExponentialMonomialWeightChartR_holds_complex : conditionalExpMonomialWeightStatement .tan true :=
  conditionalExpMonomialWeight_holds .tan true

theorem rubiExtension03_05CotLogExponentialMonomialBaseChartD_holds_complex : conditionalExpMonomialBaseStatement .cot false :=
  conditionalExpMonomialBase_holds .cot false

theorem rubiExtension03_05CotLogExponentialMonomialBaseChartR_holds_complex : conditionalExpMonomialBaseStatement .cot true :=
  conditionalExpMonomialBase_holds .cot true

theorem rubiExtension03_05CotLogExponentialMonomialWeightChartD_holds_complex : conditionalExpMonomialWeightStatement .cot false :=
  conditionalExpMonomialWeight_holds .cot false

theorem rubiExtension03_05CotLogExponentialMonomialWeightChartR_holds_complex : conditionalExpMonomialWeightStatement .cot true :=
  conditionalExpMonomialWeight_holds .cot true

theorem rubiExtension03_05TanhLogExponentialMonomialBaseChartD_holds_complex : conditionalExpMonomialBaseStatement .tanh false :=
  conditionalExpMonomialBase_holds .tanh false

theorem rubiExtension03_05TanhLogExponentialMonomialBaseChartR_holds_complex : conditionalExpMonomialBaseStatement .tanh true :=
  conditionalExpMonomialBase_holds .tanh true

theorem rubiExtension03_05TanhLogExponentialMonomialWeightChartD_holds_complex : conditionalExpMonomialWeightStatement .tanh false :=
  conditionalExpMonomialWeight_holds .tanh false

theorem rubiExtension03_05TanhLogExponentialMonomialWeightChartR_holds_complex : conditionalExpMonomialWeightStatement .tanh true :=
  conditionalExpMonomialWeight_holds .tanh true

theorem rubiExtension03_05CothLogExponentialMonomialBaseChartD_holds_complex : conditionalExpMonomialBaseStatement .coth false :=
  conditionalExpMonomialBase_holds .coth false

theorem rubiExtension03_05CothLogExponentialMonomialBaseChartR_holds_complex : conditionalExpMonomialBaseStatement .coth true :=
  conditionalExpMonomialBase_holds .coth true

theorem rubiExtension03_05CothLogExponentialMonomialWeightChartD_holds_complex : conditionalExpMonomialWeightStatement .coth false :=
  conditionalExpMonomialWeight_holds .coth false

theorem rubiExtension03_05CothLogExponentialMonomialWeightChartR_holds_complex : conditionalExpMonomialWeightStatement .coth true :=
  conditionalExpMonomialWeight_holds .coth true

end OSR.RubiExtension.Logarithms
