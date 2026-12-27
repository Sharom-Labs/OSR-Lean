module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules011To027
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Real secant–tangent recurrences with mixed exponent shifts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealSecantRaising

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def neg := Expr.app1 .neg
def inv (u : Expr) := Expr.pow u (.int (-1))
def sq (u : Expr) := Expr.pow u (.int 2)
def z := add (.var "e") (mul (.var "f") (.var "x"))
def secantBase := mul (.var "d") (.app1 .sec z)
def tangentBase := add (.var "a") (mul (.var "b") (.app1 .tan z))
def delta := add (sq (.var "a")) (sq (.var "b"))
def shifted (m n : ℤ) := mul (.pow secantBase (add (.var "m") (.int m))) (.pow tangentBase (add (.var "n") (.int n)))
def body := mul (.pow secantBase (.var "m")) (.pow tangentBase (.var "n"))
def lowered := mul (.pow secantBase (.var "m")) (.pow tangentBase (add (.var "n") (.int (-1))))
def raised (secant : Bool) :=
  if secant then shifted 2 (-1) else
    mul (.pow secantBase (.var "m")) (.pow tangentBase (add (.var "n") (.int 1)))
def exponentSum := add (.var "m") (.var "n")
def denominator (secant : Bool) := if secant then .var "m" else add (.var "m") (mul (.int 2) (.var "n"))

def raisePower (r : CalculusRule) (secant : Bool) : CalculusRule :=
  let a := Expr.var "a"
  let b := Expr.var "b"
  let f := Expr.var "f"
  let den := denominator secant
  let b₀ := if secant then b else neg b
  let c₁ := if secant then neg (mul (sq b) (mul exponentSum (inv (sq (.var "d"))))) else exponentSum
  let c₂ := mul (if secant then den else .var "n") delta
  { r with
    shape := .antiderivRec
    x := "x"
    body := body
    conditions := [.ne a (.int 0), .ne f (.int 0), .ne den (.int 0)]
    result := mul (inv (mul a den)) (add
      (add (mul (mul b₀ (inv f)) body) (mul c₁ (.var "I1"))) (mul c₂ (.var "I2")))
    integrals := [("I1", raised secant), ("I2", lowered)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Raise one exponent using the full tangent quadratic and its lower-order remainder" }

def fixedBody (dm dn : ℤ) :=
  if dm = 0 then mul (.pow secantBase (.var "m")) (.pow tangentBase (add (.var "n") (.int dn)))
  else if dn = 0 then mul (.pow secantBase (add (.var "m") (.int dm))) (.pow tangentBase (.var "n"))
  else shifted dm dn

def reduceFullQuadratic (r : CalculusRule) (raiseSecant : Bool) : CalculusRule :=
  let a := Expr.var "a"
  let b := Expr.var "b"
  let d₂ := sq (.var "d")
  let f := Expr.var "f"
  let m := Expr.var "m"
  let j := denominator false
  let p := add m (.int (-2))
  let bf := inv (mul b f)
  let df := mul d₂ (inv (sq b))
  let twice := mul (.int 2)
  let cond := if raiseSecant then [.ne f (.int 0), .ne m (.int 0)]
    else [.ne f (.int 0), .ne b (.int 0), .ne p (.int 0), .eq j (.int 0)]
  let boundary := if raiseSecant then mul (twice (mul b (inv (mul f m)))) (fixedBody 0 (-1))
    else mul (twice (mul d₂ (mul bf (inv p)))) (shifted (-2) 1)
  let c₁ := if raiseSecant then neg (mul (sq b) (mul (add j (.int (-2))) (inv (mul d₂ m))))
    else neg (twice (mul a df))
  let c₂ := if raiseSecant then delta else twice (mul delta df)
  { r with
    shape := .antiderivRec
    x := "x"
    body := body
    conditions := cond
    result := add (add boundary (mul c₁ (.var "I1"))) (mul c₂ (.var "I2"))
    integrals := if raiseSecant then [("I1", shifted 2 (-2)), ("I2", fixedBody 0 (-2))]
      else [("I1", shifted (-2) 1), ("I2", fixedBody (-2) 0)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Use the full tangent quadratic in the two mixed-power residuals" }

end RealSecantRaising

open RealSecantRaising

open Lean.Parser.Tactic in
local macro "read_secant_raising" loc:(location)? : tactic =>
  `(tactic| simp [raisePower, reduceFullQuadratic, fixedBody, RealSecantRaising.body, lowered, raised, denominator, exponentSum,
    RealSecantRaising.delta, shifted, secantBase, tangentBase, z, RealSecantRaising.add,
    RealSecantRaising.mul, RealSecantRaising.neg, RealSecantRaising.inv, RealSecantRaising.sq,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, evalWithPowers, DefinedWithPowers,
    Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, intValue_real_two,
    intValue_real_neg_one] $[$loc]?)

private theorem shift_domain {u p : ℝ} (h : RealPowerIsDefined u p) (k : ℤ) :
    RealPowerIsDefined u (p + k) := PowerDerivativeLaws.real.defined_add_int k h

private theorem shift_power {u p : ℝ} (h : RealPowerIsDefined u p) (k : ℤ) :
    u ^ (p + k) = u ^ p * u ^ k := PowerDerivativeLaws.real.pow_add_int u p k h.ne_zero

private theorem secant_product_deriv {a b d e f m n t : ℝ}
    (hc : Real.cos (e + f * t) ≠ 0)
    (hv : RealPowerIsDefined (d * RealFunctions.sec (e + f * t)) m)
    (hu : RealPowerIsDefined (a + b * Real.tan (e + f * t)) n) :
    let T := Real.tan (e + f * t)
    let v := d * RealFunctions.sec (e + f * t)
    let u := a + b * T
    HasDerivAt (fun x => (d * RealFunctions.sec (e + f * x)) ^ m *
      (a + b * Real.tan (e + f * x)) ^ n)
      (v ^ m * u ^ n * f * (m * T + n * b * (1 + T ^ 2) * u⁻¹)) t := by
  dsimp only
  have hL : HasDerivAt (fun x => e + f * x) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have hV := hasDerivAt_const_mul_sec_comp hL d hc
  have hT := hasDerivAt_real_fieldInterpretation_tan_linear e f t hc
  have hU := (hT.const_mul b).const_add a
  have hVm := PowerDerivativeLaws.real.hasDerivAt_comp_div
    (f := fun x => d * RealFunctions.sec (e + f * x)) hv hV
  have hUn := PowerDerivativeLaws.real.hasDerivAt_comp_div
    (f := fun x => a + b * Real.tan (e + f * x)) hu hU
  refine (hVm.fun_mul hUn).congr_deriv ?_
  simp only [PowerExtension.real, FieldInterpretation.real]
  field_simp [left_ne_zero_of_mul hv.ne_zero, right_ne_zero_of_mul hv.ne_zero, hu.ne_zero]

private theorem raise_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (secant : Bool) :
    (raisePower r secant).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) RealSecantRaising.body := by
  cases secant <;> (intro env hc x hF; read_secant_raising at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n at *
    obtain ⟨ha, hf, hden⟩ := hc
    have hUlow : ∀ᶠ y in 𝓝 x, RealPowerIsDefined (a + b * Real.tan (e + f * y)) (n + -1) :=
      hF.2.2.mono fun _ h => by simpa using shift_domain h (-1)
    have hUhigh : ∀ᶠ y in 𝓝 x, RealPowerIsDefined (a + b * Real.tan (e + f * y)) (n + 1) :=
      hF.2.2.mono fun _ h => by simpa using shift_domain h 1
    have hVhigh : ∀ᶠ y in 𝓝 x, RealPowerIsDefined (d * RealFunctions.sec (e + f * y)) (m + 2) :=
      hF.1.2.mono fun _ h => by simpa using shift_domain h 2
    refine ⟨⟨?_, hF.1, hF.2.1, hUlow⟩, fun Φ h1 h2 => ?_⟩
    · first | exact ⟨hF.1, hF.2.1, hUhigh⟩ | exact ⟨⟨hF.1.1, hVhigh⟩, hF.2.1, hUlow⟩
    have hv := hF.1.2.self_of_nhds
    have hu := hF.2.2.self_of_nhds
    have hd := left_ne_zero_of_mul hv.ne_zero
    refine ⟨?_, ?_⟩
    · first
      | exact ⟨Or.inl ⟨ha, hden⟩, Or.inl hf, hF⟩
      | exact ⟨Or.inl ⟨ha, hden⟩, ⟨Or.inl hf, hF⟩, Or.inl hd⟩
    have hp := secant_product_deriv hF.1.1.self_of_nhds hv hu
    simp only [← neg_mul]
    refine ((((hp.const_mul _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).const_mul _).congr_deriv ?_
    let T := Real.tan (e + f * x)
    let v := d * RealFunctions.sec (e + f * x)
    let u := a + b * T
    have hv₂ : v ^ (m + 2) = v ^ m * (d ^ 2 * (1 + T ^ 2)) := by
      have ht := (InterpretationLaws.realWithHeads E).fn.tan_sq_sec (u := e + f * x) hF.1.1.self_of_nhds
      change T ^ 2 = RealFunctions.sec (e + f * x) ^ 2 - 1 at ht
      have hsq : v ^ 2 = d ^ 2 * (1 + T ^ 2) := by
        rw [show v ^ 2 = d ^ 2 * RealFunctions.sec (e + f * x) ^ 2 by apply mul_pow]
        rw [show RealFunctions.sec (e + f * x) ^ 2 = 1 + T ^ 2 by linarith]
      rw [← hsq]
      simpa using shift_power hv 2
    have hu₁ : u ^ (n + 1) = u ^ n * u := by simpa using shift_power hu 1
    have huInv : u ^ (n + -1) = u ^ n * u⁻¹ := by simpa using shift_power hu (-1)
    dsimp only [u, v, T] at hv₂ hu₁ huInv
    simp only [hv₂, hu₁, huInv]
    generalize (d * RealFunctions.sec (e + f * x)) ^ m = V₀
    generalize (a + b * Real.tan (e + f * x)) ^ n = U₀
    have hU0 := hu.ne_zero
    generalize heq : a + b * Real.tan (e + f * x) = U₁ at hU0 ⊢
    field_simp [ha, hf, hden, hd, hU0]
    rw [← heq]
    ring

private theorem reduce_full_quadratic_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (raised : Bool) :
    (reduceFullQuadratic r raised).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) RealSecantRaising.body := by
  cases raised <;> (intro env hc x hF; read_secant_raising at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n at *
    have hC := hF.1.1.self_of_nhds
    have hv := hF.1.2.self_of_nhds
    have hu := hF.2.2.self_of_nhds
    let T := Real.tan (e + f * x)
    let v := d * RealFunctions.sec (e + f * x)
    let u := a + b * T
    have ht := (InterpretationLaws.realWithHeads E).fn.tan_sq_sec (u := e + f * x) hC
    change T ^ 2 = RealFunctions.sec (e + f * x) ^ 2 - 1 at ht
    have hsq : v ^ 2 = d ^ 2 * (1 + T ^ 2) := by
      rw [show v ^ 2 = d ^ 2 * RealFunctions.sec (e + f * x) ^ 2 by apply mul_pow]
      rw [show RealFunctions.sec (e + f * x) ^ 2 = 1 + T ^ 2 by linarith]
  · obtain ⟨hf, hb, hp, hJ⟩ := hc
    have hVlow : ∀ᶠ y in 𝓝 x, RealPowerIsDefined (d * RealFunctions.sec (e + f * y)) (m + -2) :=
      hF.1.2.mono fun _ h => by simpa using shift_domain h (-2)
    have hUhigh : ∀ᶠ y in 𝓝 x, RealPowerIsDefined (a + b * Real.tan (e + f * y)) (n + 1) :=
      hF.2.2.mono fun _ h => by simpa using shift_domain h 1
    have hfirst := And.intro (And.intro hF.1.1 hVlow) (And.intro hF.2.1 hUhigh)
    refine ⟨⟨hfirst, ⟨hF.1.1, hVlow⟩, hF.2⟩, fun Φ h1 h2 =>
      ⟨⟨⟨⟨Or.inl ⟨hb, hf⟩, Or.inl hp⟩, hfirst⟩, Or.inl hb⟩, ?_⟩⟩
    have hD := secant_product_deriv hC hVlow.self_of_nhds hUhigh.self_of_nhds
    simp only [← neg_mul]
    refine (((hD.const_mul _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
    have hvEq : v ^ m = v ^ (m + -2) * v ^ 2 := by
      have h := shift_power hVlow.self_of_nhds 2
      norm_num at h
      simpa only [show m + -2 + 2 = m by ring] using h
    have huEq : u ^ (n + 1) = u ^ n * u := by simpa using shift_power hu 1
    rw [hsq] at hvEq
    dsimp only [v, u, T] at hvEq huEq
    simp only [hvEq, huEq]
    generalize (d * RealFunctions.sec (e + f * x)) ^ (m + -2) = V₀
    generalize (a + b * Real.tan (e + f * x)) ^ n = U₀
    have hU0 := hu.ne_zero
    generalize heq : a + b * Real.tan (e + f * x) = U₁ at hU0 ⊢
    field_simp [hb, hf, hp, hU0]
    rw [← heq, show m = -(2 * n) by linarith]
    ring
  · obtain ⟨hf, hm⟩ := hc
    have hd := left_ne_zero_of_mul hv.ne_zero
    have hVhigh : ∀ᶠ y in 𝓝 x, RealPowerIsDefined (d * RealFunctions.sec (e + f * y)) (m + 2) :=
      hF.1.2.mono fun _ h => by simpa using shift_domain h 2
    have hUlow : ∀ᶠ y in 𝓝 x, RealPowerIsDefined (a + b * Real.tan (e + f * y)) (n + -1) :=
      hF.2.2.mono fun _ h => by simpa using shift_domain h (-1)
    have hUlower : ∀ᶠ y in 𝓝 x, RealPowerIsDefined (a + b * Real.tan (e + f * y)) (n + -2) :=
      hF.2.2.mono fun _ h => by simpa using shift_domain h (-2)
    refine ⟨⟨⟨⟨hF.1.1, hVhigh⟩, hF.2.1, hUlower⟩, hF.1, hF.2.1, hUlower⟩, fun Φ h1 h2 =>
      ⟨⟨⟨Or.inl ⟨hf, hm⟩, hF.1, hF.2.1, hUlow⟩, Or.inl ⟨hd, hm⟩⟩, ?_⟩⟩
    have hD := secant_product_deriv hC hv hUlow.self_of_nhds
    simp only [← neg_mul]
    refine (((hD.const_mul _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
    have hvEq : v ^ (m + 2) = v ^ m * v ^ 2 := by simpa using shift_power hv 2
    have huEq : u ^ (n + -1) = u ^ n * u⁻¹ := by simpa using shift_power hu (-1)
    have huEq₂ : u ^ (n + -2) = u ^ n * (u ^ 2)⁻¹ := by simpa using shift_power hu (-2)
    rw [hsq] at hvEq
    dsimp only [v, u, T] at hvEq huEq huEq₂
    simp only [hvEq, huEq, huEq₂]
    generalize (d * RealFunctions.sec (e + f * x)) ^ m = V₀
    generalize (a + b * Real.tan (e + f * x)) ^ n = U₀
    have hU0 := hu.ne_zero
    generalize heq : a + b * Real.tan (e + f * x) = U₁ at hU0 ⊢
    field_simp [hf, hm, hd, hU0]
    rw [← heq]
    ring

/-- Keep the lower tangent power as a second residual instead of assuming an isotropic binomial. -/
def rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic : CalculusRule :=
  { raisePower rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction true with
    id := "integration.rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic" }

def rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic_holds_real :
    rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact raise_holds E rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction true

/-- Keep the lower tangent power as a second residual instead of assuming an isotropic binomial. -/
def rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic : CalculusRule :=
  { raisePower rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction true with
    id := "integration.rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic" }

def rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic_holds_real :
    rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact raise_holds E rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction true

/-- Keep the lower tangent power as a second residual instead of assuming an isotropic binomial. -/
def rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic : CalculusRule :=
  { raisePower rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction false with
    id := "integration.rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic" }

def rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic_holds_real :
    rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact raise_holds E rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction false

/-- Keep the lower tangent power as a second residual instead of assuming an isotropic binomial. -/
def rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic : CalculusRule :=
  { raisePower rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReduction false with
    id := "integration.rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic" }

def rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic_holds_real :
    rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact raise_holds E rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReduction false

/-- The second residual restores the nonzero constant term of the tangent quadratic. -/
def rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic : CalculusRule :=
  { reduceFullQuadratic rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction false with
    id := "integration.rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic" }

def rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic_holds_real :
    rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact reduce_full_quadratic_holds E rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction false

/-- The second residual restores the nonzero constant term of the tangent quadratic. -/
def rubi04_03_01_02Rule011SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic : CalculusRule :=
  { reduceFullQuadratic rubi04_03_01_02Rule011SecPowerTimesPowerOfLinearInTanReduction true with
    id := "integration.rubi04_03_01_02Rule011SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic" }

def rubi04_03_01_02Rule011SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule011SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic_holds_real :
    rubi04_03_01_02Rule011SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule011SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule011SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact reduce_full_quadratic_holds E rubi04_03_01_02Rule011SecPowerTimesPowerOfLinearInTanReduction true

private def sample (secant : Bool) (s : String) : ℝ :=
  if s = "e" then -1 else if s = "m" then (if secant then -5 else 5) / 2
  else if s = "n" then (if secant then 3 else -3) / 2 else 1

private theorem secant_raising_instance_5 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (sample true) c) ∧
      DefinedWithPowers I P (sample true) r.body := by
  simp only [rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic]
  read_secant_raising
  norm_num [sample, RealFunctions.sec, RealPowerIsDefined]

private theorem secant_raising_instance_12 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (sample true) c) ∧
      DefinedWithPowers I P (sample true) r.body := by
  simp only [rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic]
  read_secant_raising
  norm_num [sample, RealFunctions.sec, RealPowerIsDefined]

private theorem secant_raising_instance_17 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (sample false) c) ∧
      DefinedWithPowers I P (sample false) r.body := by
  simp only [rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic]
  read_secant_raising
  norm_num [sample, RealFunctions.sec, RealPowerIsDefined]

private theorem secant_raising_instance_19 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (sample false) c) ∧
      DefinedWithPowers I P (sample false) r.body := by
  simp only [rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic]
  read_secant_raising
  norm_num [sample, RealFunctions.sec, RealPowerIsDefined]

private theorem secant_mixed_instance_6 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic
    let s : String → ℝ := fun s =>
      if s = "e" then -1 else if s = "m" then 5/2 else if s = "n" then -5/4 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic]
  read_secant_raising
  norm_num [RealFunctions.sec, RealPowerIsDefined]

private theorem secant_mixed_instance_11 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule011SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic
    let s : String → ℝ := fun s =>
      if s = "e" then -1 else if s = "m" then -5/2 else if s = "n" then 5/2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_02Rule011SecPowerTimesPowerOfLinearInTanReductionRealFullQuadratic]
  read_secant_raising
  norm_num [RealFunctions.sec, RealPowerIsDefined]

end OSR.Rubi
