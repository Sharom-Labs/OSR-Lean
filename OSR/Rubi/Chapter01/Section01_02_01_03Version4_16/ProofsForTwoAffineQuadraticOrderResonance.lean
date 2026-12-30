module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Two affine weights at a vanishing printed order divisor

When `2p+3=0`, multiplication of the differentiated prefactor has
no quadratic term. The remaining two coefficients are solved together
using the discriminant. If the radicand instead drops to degree one,
write both weights in its affine coordinate and use positive integer
shifts of its power.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample

namespace TwoAffineQuadraticResonance

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev inv (A : Expr) := Expr.pow A (z (-1))
abbrev x := v "x"
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev p := v "p"
abbrev quadraticBase := add (add a (mul b x)) (mul c (.pow x (z 2)))
abbrev Δ := add (.pow b (z 2)) (mul (mul (mul (z (-1)) (z 4)) a) c)
abbrev m₂ := mul (v "e") (v "g")
abbrev m₁ := add (mul (v "e") (v "f")) (mul (v "d") (v "g"))
abbrev m₀ := mul (v "d") (v "f")
abbrev order := add (mul (z 2) p) (z 3)
abbrev u := mul (add (mul (mul (z 4) a) m₁) (mul (mul (z (-2)) b) m₀)) (inv Δ)
abbrev w := mul (add (mul (mul (z 2) b) m₁) (mul (mul (z (-4)) c) m₀)) (inv Δ)

end TwoAffineQuadraticResonance

open TwoAffineQuadraticResonance

/-- Keep the source, result, and only the actual written selectors. -/
def rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:13"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 0),
    .ne (.var "p") (.int (-1))] }

/-- The quadratic term vanishes at the written resonance; use the two lower coefficients. -/
def rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm.id ++ "AtOrderResonance"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:13"
    conditions := [.ne Δ (z 0), .eq m₂ (z 0), .eq order (z 0)]
    result := mul (add u (mul w x)) (.pow quadraticBase (add p (z 1))) }

/-- Invert the two-by-two derivative coefficient map with determinant `-Δ/4`. -/
private theorem resonance_coefficients {K : Type} [Field K] [CharZero K]
    (a b c F G U V : K) (hΔ : b^2 - 4*a*c ≠ 0)
    (hu : U = (4*a*G - 2*b*F)/(b^2-4*a*c))
    (hv : V = (2*b*G - 4*c*F)/(b^2-4*a*c)) :
    V*a - U*b/2 = F ∧ V*b/2 - U*c = G := by
  subst U V
  generalize hδ : b^2 - 4*a*c = δ at hΔ ⊢
  constructor <;> field_simp [hΔ] <;> rw [← hδ] <;> ring

private theorem resonance_holds {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance.conditions
      rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm.body rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance.result := by
  intro env hc t ht
  simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm, quadraticBase, Δ, m₂, order, v, z, a, b, c, p, x, add, mul,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, L.pow_two] at hc ht
  simp only [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance, v, z, x, a, b, c, p, quadraticBase, Δ, u, w, add, mul,
    inv, m₀, m₁, DefinedWithPowers, evalWithPowers, L.pow_two, L.pow_neg_one, Int.cast_ofNat,
    Int.cast_neg, Int.cast_one, Function.update_of_ne, Function.update_self, String.reduceEq,
    not_false_eq_true, true_and, and_true, Expr.closed, Bool.false_eq_true, false_and, false_or]
  simp only [Function.update, ite_eq_right (by decide : "a" ≠ "x"), ite_eq_right (by decide : "b" ≠ "x"),
    ite_eq_right (by decide : "c" ≠ "x"), ite_eq_right (by decide : "d" ≠ "x"), ite_eq_right (by decide : "e" ≠ "x"),
    ite_eq_right (by decide : "f" ≠ "x"), ite_eq_right (by decide : "g" ≠ "x"), ite_eq_right (by decide : "p" ≠ "x")]
  generalize env "a" = a₀, env "b" = b₀, env "c" = c₀, env "d" = d₀, env "e" = e₀,
    env "f" = f₀, env "g" = g₀, env "p" = p₀ at *
  obtain ⟨hΔ, h₂, hp⟩ := hc
  have hΔ' : b₀^2 - 4*a₀*c₀ ≠ 0 := by convert hΔ using 1 <;> ring
  let U := (4*a₀*(e₀*f₀+d₀*g₀)-2*b₀*(d₀*f₀))/(b₀^2-4*a₀*c₀)
  let V := (2*b₀*(e₀*f₀+d₀*g₀)-4*c₀*(d₀*f₀))/(b₀^2-4*a₀*c₀)
  obtain ⟨hU, hV⟩ := resonance_coefficients a₀ b₀ c₀ (d₀*f₀) (e₀*f₀+d₀*g₀) U V hΔ' rfl rfl
  have hq := ht.self_of_nhds
  have hqn := L.ne_zero _ _ hq
  have hpow := hasDerivAt_pow_add_one L (f := fun y => a₀+b₀*y+c₀*y^2) hq (hasDerivAt_trinomial a₀ b₀ c₀ t)
  have hder := (hasDerivAt_line U V t).mul hpow
  have hpoly : V*(a₀+b₀*t+c₀*t^2) + (U+V*t)*(p₀+1)*(b₀+2*c₀*t) =
      (d₀+e₀*t)*(f₀+g₀*t) := by
    have hp' : p₀+1 = -(1/2) := by linear_combination (1/2 : K) * hp
    rw [hp']
    have hm₂ := mul_eq_zero.mpr h₂
    linear_combination hU + t*hV - t^2*hm₂
  have hU' : (4*a₀*(e₀*f₀+d₀*g₀) + -(2*b₀*(d₀*f₀))) * (b₀^2 + -(4*a₀*c₀))⁻¹ = U := by
    simp only [U, div_eq_mul_inv]; congr 1 <;> ring
  have hV' : (2*b₀*(e₀*f₀+d₀*g₀) + -(4*c₀*(d₀*f₀))) * (b₀^2 + -(4*a₀*c₀))⁻¹ = V := by
    simp only [V, div_eq_mul_inv]; congr 1 <;> ring
  have hdef := ht.mono fun y hy => L.defined_add_one hy
  simp [hΔ, Expr.closed]
  refine ⟨hdef, ?_⟩
  rw [hU', hV']
  convert hder using 1
  rw [L.pow_add_one _ hqn]
  linear_combination -P.pow (a₀+b₀*t+c₀*t^2) p₀ * hpoly

theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance_holds_real : rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance.HoldsForAllExponents .real :=
  resonance_holds PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance_holds_complex : rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (resonance_holds PowerDerivativeLaws.complex)

private noncomputable def witness {K : Type} [Field K] (s : String) : K :=
  if s = "p" then -3/2 else if s = "b" ∨ s = "g" then 0 else 1

private theorem real_witness : ∀ᶠ t : ℝ in 𝓝 1, 0 < 1+t^2 :=
  Filter.Eventually.of_forall fun t => by positivity

private theorem complex_witness : ∀ᶠ t : ℂ in 𝓝 1, 1+t^2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun t : ℂ => 1+t^2) 1 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

local macro "read_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Function.update,
    evalWithPowers, FieldInterpretation.complex, intValue?_eq_some_iff, Expr.variesWith, Expr.varList,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex,
    PowerExtension.complex, Complex.cpow_natCast, Complex.cpow_neg_one])

/-- The printed divisor is zero at a regular real source point of the written rule. -/
theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted_not_holds_real : ¬ rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted) rfl (witness : String → ℝ) 1 ?_ ?_ ?_
  · real_defined [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm, witness]
  · filter_upwards [real_witness] with t h
    real_defined [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm, witness, h, h.ne']
  · real_defined [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm, witness, Real.rpow_natCast, Real.rpow_neg_one]

/-- The same witness lies off the complex cut of the varying power. -/
theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted_not_holds_complex : ¬ rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted) rfl (witness : String → ℂ) 1 ?_ ?_ ?_
  · read_complex [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm, witness]
  · filter_upwards [complex_witness] with t h
    read_complex [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm, witness, h, Complex.slitPlane_ne_zero h]
  · read_complex [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm, witness]

end OSR.Rubi
