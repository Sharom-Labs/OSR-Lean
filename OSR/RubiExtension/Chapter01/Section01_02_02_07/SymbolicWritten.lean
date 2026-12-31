module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.SymbolicQuartic
import OSR.SymbolicDerivative.ComplexInverseFunctions

@[expose] public section

/-! # Written centered Appell forms for quartic quotients -/
namespace OSR.RubiExtension.QuarticQuotients

open OSR.Toolkit OSR.RubiExtension.Trinomials.SymbolicBinomialOrder

noncomputable section

variable {K : Type} [Field K]

def quarticDiscriminant (a b c : K) : K := b^2-4*a*c

def quarticRoot (b c delta : K) : K := (-b+delta)/(2*c)

private theorem quartic_roots_regular {a b c delta : K} (ha : a ≠ 0) (hc : c ≠ 0)
    (h2 : (2 : K) ≠ 0) (hDelta : delta^2 = quarticDiscriminant a b c)
    (hneq : quarticDiscriminant a b c ≠ 0) :
    let r := quarticRoot b c delta
    let s := quarticRoot b c (-delta)
    r ≠ 0 ∧ s ≠ 0 ∧ r ≠ s ∧ ∀ u, poleWeight a b c u = c*((u-r)*(u-s)) := by
  intro r s
  have hQ (u : K) : poleWeight a b c u = c*((u-r)*(u-s)) := by
    rw [quadratic_factor_witness hc h2 hDelta]
    dsimp [r,s,quarticRoot]
    simp only [sub_eq_add_neg]
  have hA := hQ 0
  simp only [poleWeight, mul_zero, pow_zero, zero_pow two_ne_zero, add_zero, zero_sub] at hA
  have hn : delta ≠ 0 := by intro hz; apply hneq; rw [← hDelta,hz]; simp
  refine ⟨fun hz => ha (by rw [hA,hz]; simp),fun hz => ha (by rw [hA,hz]; simp),?_,hQ⟩
  intro he
  dsimp [r,s,quarticRoot] at he
  have h := mul_right_cancel₀ (inv_ne_zero (mul_ne_zero h2 hc)) (by simpa only [div_eq_mul_inv] using he)
  have hz : (2 : K)*delta = 0 := by linear_combination h
  exact (mul_ne_zero h2 hn) hz

/-- Real version of the written result. The radical that selects the two
roots must itself be real; every remaining test is on an Appell factor. -/
def RealQuarticSymbolicStatement (pure linear : Bool) : Prop :=
  ∀ (A B C a b c d e q x : ℝ),
  let b := if pure then 0 else b
  let C := if linear then 0 else C
  0 < d → a ≠ 0 → c ≠ 0 → 0 < quarticDiscriminant a b c →
  (¬ ∃ n : ℤ, 2*q = n) →
  let delta := Real.sqrt (quarticDiscriminant a b c)
  let r := quarticRoot b c delta
  let s := quarticRoot b c (-delta)
  (-e/d)*x^2 < 1 → x^2 ≠ r → x^2 ≠ s →
  (¬ DormantPole A B C r s → r⁻¹*x^2 < 1) → (¬ DormantPole A B C s r → s⁻¹*x^2 < 1) →
  HasDerivAt (symbolicQuarticPrimitive A B C r s (d^q/c^2)
    (fun z n => realTerm (-e/d) z⁻¹ q n))
    (poleWeight A B C (x^2) * (d+e*x^2)^q / (poleWeight a b c (x^2))^2) x

/-- Principal-complex interpretation of the same written result. A positive
real intercept makes the argument of the constant factor zero. -/
def ComplexQuarticSymbolicStatement (pure linear : Bool) : Prop :=
  ∀ (A B C a b c e q x : ℂ) (d : ℝ),
  let b := if pure then 0 else b
  let C := if linear then 0 else C
  0 < d → a ≠ 0 → c ≠ 0 → quarticDiscriminant a b c ≠ 0 →
  (¬ ∃ n : ℤ, 2*q = n) →
  let delta := ComplexFunctions.sqrt (quarticDiscriminant a b c)
  let r := quarticRoot b c delta
  let s := quarticRoot b c (-delta)
  1-(-e/(d : ℂ))*x^2 ∈ Complex.slitPlane →
  x^2 ≠ r → x^2 ≠ s →
  (¬ DormantPole A B C r s → 1-r⁻¹*x^2 ∈ Complex.slitPlane) →
  (¬ DormantPole A B C s r → 1-s⁻¹*x^2 ∈ Complex.slitPlane) →
  HasDerivAt (symbolicQuarticPrimitive A B C r s ((d : ℂ)^q/c^2)
    (fun z n => complexTerm (-e/(d : ℂ)) z⁻¹ q n))
    (poleWeight A B C (x^2) * ((d : ℂ)+e*x^2)^q / (poleWeight a b c (x^2))^2) x

private theorem real_chart (pure linear : Bool) : RealQuarticSymbolicStatement pure linear := by
  intro A B C a b c d e q x b' C' hd ha hc hDisc _ delta r s hD hxr hxs hR hS
  obtain ⟨hr,hs,hrs,hQ⟩ := quartic_roots_regular ha hc two_ne_zero (Real.sq_sqrt hDisc.le) hDisc.ne'
  exact real_symbolic_quartic hd hr hs hrs hQ hD hxr hxs hR hS

private theorem complex_chart (pure linear : Bool) : ComplexQuarticSymbolicStatement pure linear := by
  intro A B C a b c e q x d b' C' hd ha hc hDisc _ delta r s hD hxr hxs hR hS
  obtain ⟨hr,hs,hrs,hQ⟩ := quartic_roots_regular ha hc two_ne_zero
    (OSR.SymbolicDerivative.FnC.sqrt_sq (quarticDiscriminant a b' c)) hDisc
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hp : (d : ℂ).arg + (1 - (-e/(d : ℂ))*x^2).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hd.le,zero_add]
    exact Complex.arg_mem_Ioc _
  exact complex_symbolic_quartic hd' hr hs hrs hQ hD hp hxr hxs hR hS

theorem weighted_symbolic_holds_real : RealQuarticSymbolicStatement false false := real_chart false false

theorem weighted_symbolic_holds_complex : ComplexQuarticSymbolicStatement false false := complex_chart false false

theorem linear_symbolic_holds_real : RealQuarticSymbolicStatement false true := real_chart false true

theorem linear_symbolic_holds_complex : ComplexQuarticSymbolicStatement false true := complex_chart false true

theorem pure_weighted_symbolic_holds_real : RealQuarticSymbolicStatement true false := real_chart true false

theorem pure_weighted_symbolic_holds_complex : ComplexQuarticSymbolicStatement true false := complex_chart true false

theorem pure_linear_symbolic_holds_real : RealQuarticSymbolicStatement true true := real_chart true true

theorem pure_linear_symbolic_holds_complex : ComplexQuarticSymbolicStatement true true := complex_chart true true

end
end OSR.RubiExtension.QuarticQuotients
