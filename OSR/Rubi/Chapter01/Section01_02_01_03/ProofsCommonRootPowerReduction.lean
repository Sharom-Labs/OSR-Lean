module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.LinearCombination
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules025To042WithPowersOfLinearAndQuadratic
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Integration at a common root without an integer weight exponent -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace CommonRootPower

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev v := Expr.var
abbrev i := Expr.int
abbrev inv (a : Expr) := Expr.pow a (.int (-1))
def first := add (v "d") (mul (v "e") (v "x"))
def quad := add (add (v "a") (mul (v "b") (v "x"))) (mul (v "c") (.pow (v "x") (i 2)))
def normFactor := inv (.pow (v "e") (i 2))
def second := mul (add (add (mul (v "b") (v "e")) (mul (mul (i (-1)) (v "c")) (v "d")))
  (mul (mul (v "c") (v "e")) (v "x"))) normFactor

def resultant := add (mul (v "b") (v "e")) (mul (mul (i (-2)) (v "c")) (v "d"))
def slopeAtRoot := mul resultant normFactor

def rootPoint := mul (mul (i (-1)) (v "d")) (inv (v "e"))
def order := add (mul (i (-1)) (v "m")) (i (-1))
def constant := mul (.pow rootPoint (v "n")) (.pow slopeAtRoot order)
def rootQuad := Expr.app2 .root quad (i 2)
def reciprocal := inv (mul first rootQuad)
def weight := mul (.pow (v "x") (v "n")) (.pow second order)

def boundary := mul (mul (mul (i (-2)) constant) (inv (mul (v "e") slopeAtRoot)))
  (mul rootQuad (inv first))
def result := add boundary (v "I1")
def residual := mul (add weight (mul (i (-1)) constant)) reciprocal

def conditions : List Condition :=
  [.eq (add (add (mul (v "c") (.pow (v "d") (i 2)))
    (mul (mul (mul (i (-1)) (v "b")) (v "d")) (v "e"))) (mul (v "a") (.pow (v "e") (i 2)))) (i 0),
   .int (v "m"), .eq (add (v "m") (v "p")) (mul (i (-3)) (inv (i 2))),
   .ne resultant (i 0), .defined (.pow rootPoint (v "n"))]

def rewrite : CalculusRule := { rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction with
  conditions := conditions
  result := result
  integrals := [("I1", residual)] }

/-- Factoring a shared affine root lowers the quadratic power to an inverse square root. -/
theorem common_root_reciprocal_value {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {u v q p : 𝕜} {m : ℤ} (h : q = u*v) (hu : u ≠ 0) (hv : v ≠ 0)
    (hp : P.powDefined q p) (he : (m : 𝕜) + p = -3*2⁻¹) :
    I.rootDefined q 2 ∧ P.pow u m * P.pow q p = v^(-m-1) * (u * I.root q 2)⁻¹ := by
  have hq := L.pow.ne_zero _ _ hp
  have ht : p = 2⁻¹ + ((-m-2 : ℤ) : 𝕜) := by push_cast; linear_combination he
  have hr := L.root_of_half q p (-m-1) hp (by rw [ht]; push_cast; ring)
  have hR := L.root_ne_zero hr hq
  have hRp := L.root_sq q hr
  have hpv := (L.pow_eq_of_half_integer_exponent (-m-2) hp ht rfl).2
  refine ⟨hr, ?_⟩
  rw [L.pow.pow_int, hpv, h, mul_zpow, show -m-2 = -m-1-1 by omega,
    zpow_sub₀ hu, zpow_sub₀ hv, zpow_one, zpow_one]
  have huR : u ^ m * (u ^ (-m - 1) / u) = (u ^ 2)⁻¹ := by
    rw [← mul_div_assoc, ← zpow_add₀ hu, show m + (-m - 1) = -1 by omega, zpow_neg_one]
    field_simp
  rw [show u^m * (I.root (u*v) 2 * (u^(-m-1)/u*(v^(-m-1)/v))) =
    (u^m*(u^(-m-1)/u)) * I.root (u*v) 2 * (v^(-m-1)/v) by ring, huR]
  rw [h] at hRp hR
  generalize I.root (u*v) 2 = R at *
  field_simp
  linear_combination hRp

private theorem rewrite_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rewrite.conditions rewrite.body rewrite.result rewrite.integrals := by
  refine L.reduction_holds (derivative% rewrite) rfl (by decide) fun env hc x hF => ?_
  simp only [rewrite, conditions, rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction,
    result, residual, boundary, weight, reciprocal, first, quad, rootQuad, constant, rootPoint,
    slopeAtRoot, resultant, second, normFactor, order] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false, Function.update_of_ne, Function.update_self,
    IsDifferentiableTerm, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, or_true, true_or, not_false_eq_true, true_and, and_true, zpow_neg_one,
    residual, weight, reciprocal, first, quad, rootQuad, constant, rootPoint, slopeAtRoot, resultant, second, normFactor, order]
  read_rule
  simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or] at ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "n" = n, env "m" = m, env "p" = p at hc hF ⊢
  obtain ⟨ha, ⟨j, rfl⟩, hp, hk', -, hA⟩ := hc
  have he : e ≠ 0 := by
    intro h
    subst e
    simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at ha hk'
    rcases mul_eq_zero.mp ha with hc | hd
    · exact hk' (by rw [hc]; ring)
    · have hd' : d = 0 := by by_contra h; exact pow_ne_zero 2 h hd
      exact hk' (by rw [hd']; ring)
  have he2 := pow_ne_zero 2 he
  have hk := mul_ne_zero hk' (inv_ne_zero he2)
  have hneg := L.pow.pow_neg_one e
  rw [hneg] at hA
  obtain ⟨⟨hn, hm⟩, hq⟩ := hF
  let U := d + e*x
  let T := (b*e + -1*c*d + c*e*x) * (e^2)⁻¹
  let K := (b*e + -2*c*d) * (e^2)⁻¹
  let Q := a+b*x+c*x^2
  have hU : U ≠ 0 := L.pow.ne_zero _ _ hm
  have hQ : Q ≠ 0 := L.pow.ne_zero _ _ hq
  have hprod : Q = U*T := by
    dsimp [Q, U, T]
    field_simp
    linear_combination ha
  have hT : T ≠ 0 := fun h => hQ (by rw [hprod, h, mul_zero])
  obtain ⟨hr, hval⟩ := common_root_reciprocal_value L hprod hU hT hq hp
  have hR := L.root_ne_zero hr hQ
  have hR2 := L.root_sq Q hr
  have horder : -1 * (j : 𝕜) + -1 = ((-j-1 : ℤ) : 𝕜) := by push_cast; ring
  rw [horder]
  have hTK := And.intro he2 (L.pow.int_defined _ (-j-1) hk)
  have hTA := And.intro he hA
  refine ⟨⟨⟨⟨hn, he2, L.pow.int_defined _ (-j-1) hT⟩, hTA, hTK⟩, hr, mul_ne_zero hU hR⟩, ?_⟩
  refine ⟨⟨⟨⟨⟨hTA, hTK⟩, he2, mul_ne_zero he hk⟩, hr, hU⟩, fun _ => hQ⟩, ?_⟩
  change -2 * (P.pow (-1*d*e⁻¹) n * P.pow K _) * (e*K)⁻¹ *
    (2⁻¹ * (I.root Q 2 * Q⁻¹) * (b+c*(2*x)) * U⁻¹ + I.root Q 2 * (-1 * (U^2)⁻¹ * e)) +
      (P.pow x n * P.pow T _ + -1 * (P.pow (-1*d*e⁻¹) n * P.pow K _)) * (U * I.root Q 2)⁻¹ =
        P.pow x n * P.pow U j * P.pow Q p
  rw [mul_assoc (P.pow x n), hval, L.pow.pow_int, L.pow.pow_int]
  have hdiff : (b+c*(2*x))*U - 2*e*Q = -(e*K*U) := by
    dsimp [U, Q, K]
    field_simp
    linear_combination -2 * ha
  generalize I.root Q 2 = R at hR hR2 ⊢
  generalize (b+c*(2*x)) = D at hdiff ⊢
  generalize P.pow (-1*d*e⁻¹) n * K^(-j-1) = A
  generalize P.pow x n = X
  generalize T^(-j-1) = V
  change K ≠ 0 at hk
  clear_value U K Q

  field_simp
  rw [hR2]
  linear_combination -A * Q * hdiff

def zeroRewrite : CalculusRule := { rewrite with
  conditions := [.eq (v "d") (i 0), .eq (v "a") (i 0), .int (v "m"),
    .eq (add (v "m") (v "p")) (mul (i (-3)) (inv (i 2)))]
  result := v "I1"
  integrals := [("I1", mul weight reciprocal)] }

private theorem zero_rewrite_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" zeroRewrite.conditions zeroRewrite.body zeroRewrite.result zeroRewrite.integrals := by
  refine L.reduction_holds (derivative% zeroRewrite) rfl (by decide) fun env hc x hF => ?_
  simp only [zeroRewrite, rewrite, rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction,
    weight, reciprocal, first, quad, rootQuad, second, normFactor, order] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true,
    weight, reciprocal, first, quad, rootQuad, second, normFactor, order]
  read_rule
  simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or]
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "n" = n, env "m" = m, env "p" = p at hc hF ⊢
  obtain ⟨rfl, rfl, ⟨j, rfl⟩, hp⟩ := hc
  simp only [mul_zero, zero_add, add_zero] at hF ⊢
  obtain ⟨⟨hn, hm⟩, hq⟩ := hF
  let U := e*x
  let Q := b*x+c*x^2
  let T := (b*e+c*e*x)*(e^2)⁻¹
  have hU : U ≠ 0 := L.pow.ne_zero _ _ hm
  have he : e ≠ 0 := fun h => hU (by simp [U, h])
  have he2 := pow_ne_zero 2 he
  have hQ : Q ≠ 0 := L.pow.ne_zero _ _ hq
  have hprod : Q = U*T := by dsimp [Q, U, T]; field_simp
  have hT : T ≠ 0 := fun h => hQ (by rw [hprod, h, mul_zero])
  obtain ⟨hr, hval⟩ := common_root_reciprocal_value L hprod hU hT hq hp
  rw [show -1 * (j : 𝕜) + -1 = ((-j-1 : ℤ) : 𝕜) by push_cast; ring]
  refine ⟨⟨⟨hn, he2, L.pow.int_defined _ _ hT⟩, hr, mul_ne_zero hU (L.root_ne_zero hr hQ)⟩, ?_⟩
  change True ∧ P.pow x n * P.pow T _ * (U * I.root Q 2)⁻¹ = P.pow x n * P.pow U j * P.pow Q p
  exact ⟨trivial, by rw [mul_assoc (P.pow x n) (P.pow U j), hval, L.pow.pow_int, mul_assoc]⟩

end CommonRootPower

open CommonRootPower

/-- Evaluate the weight at the common root without splitting constant powers. -/
def rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight : CalculusRule where
  id := "integration.rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:107"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction.body
  result := result
  integrals := [("I1", residual)]
  independent := rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction.independent
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .eq (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0),
    .defined (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.var "n"))]
  priority := rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction.priority
  description := "RUBI 1.2.1.3 #107: Evaluate the weight at the common root without splitting constant powers."
  provenance := rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction.provenance

/-- The rule uses no external heads. -/
noncomputable def rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.heads : List OSR.HeadSemantics := []

theorem rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight_holds_real :
    rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.heads .real :=
  ⟨by simp [rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.heads, AllHeadsHaveMeaning],
    fun E _ => rewrite_holds (InterpretationLaws.realWithHeads E)⟩

example :
    let env : String → ℝ := fun k => if k = "n" then 1/2 else if k = "m" then 0 else if k = "p" then -3/2
      else if k = "d" then -1 else if k = "a" then -2 else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.body := by
  norm_num [rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight, rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  exact ⟨(0 : ℤ), by simp⟩


theorem rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight_holds_off_all_cuts :
    rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.HoldsOffAllCutsWithHeads rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.heads .complex :=
  ⟨by simp [rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.heads, AllHeadsHaveMeaning],
    fun E _ => rewrite_holds (InterpretationLaws.complexWithHeads E)⟩



/-- Evaluate the weight at the common root without splitting constant powers. -/
def rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight : CalculusRule where
  id := "integration.rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:108"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction.body
  result := result
  integrals := [("I1", residual)]
  independent := rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction.independent
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .eq (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0),
    .defined (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.var "n"))]
  priority := rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction.priority
  description := "RUBI 1.2.1.3 #108: Evaluate the weight at the common root without splitting constant powers."
  provenance := rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction.provenance

/-- The rule uses no external heads. -/
noncomputable def rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.heads : List OSR.HeadSemantics := []

theorem rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight_holds_real :
    rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.heads .real :=
  ⟨by simp [rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.heads, AllHeadsHaveMeaning],
    fun E _ => rewrite_holds (InterpretationLaws.realWithHeads E)⟩

example :
    let env : String → ℝ := fun k => if k = "n" then 1/2 else if k = "m" then 0 else if k = "p" then -3/2
      else if k = "d" then -1 else if k = "a" then -2 else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.body := by
  norm_num [rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight, rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  exact ⟨(0 : ℤ), by simp⟩


theorem rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight_holds_off_all_cuts :
    rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.HoldsOffAllCutsWithHeads rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.heads .complex :=
  ⟨by simp [rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.heads, AllHeadsHaveMeaning],
    fun E _ => rewrite_holds (InterpretationLaws.complexWithHeads E)⟩



/-- At a zero common root, normalize the residual without evaluating a power at zero. -/
def rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroRootArbitraryWeight : CalculusRule where
  id := "integration.rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroRootArbitraryWeight"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:107"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction.body
  result := v "I1"
  integrals := [("I1", mul weight reciprocal)]
  independent := rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction.independent
  conditions := [.eq (.var "d") (.int 0), .eq (.var "a") (.int 0), .int (.var "m"),
    .eq (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))]
  priority := rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction.priority
  description := "RUBI 1.2.1.3 #107: At a zero common root, normalize the residual without evaluating a power at zero."
  provenance := rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction.provenance

theorem rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroRootArbitraryWeight_holds_real :
    rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroRootArbitraryWeight.HoldsForAllExponents .real :=
  zero_rewrite_holds InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "n" then 1/2 else if k = "m" then 0 else if k = "p" then -3/2
      else if k = "d" then 0 else if k = "a" then 0 else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroRootArbitraryWeight.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroRootArbitraryWeight.body := by
  norm_num [rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroRootArbitraryWeight, rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  exact ⟨(0 : ℤ), by simp⟩


theorem rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroRootArbitraryWeight_holds_complex :
    rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroRootArbitraryWeight.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  zero_rewrite_holds InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "n" then 1/2 else if k = "m" then 0 else if k = "p" then -3/2
      else if k = "d" then 0 else if k = "a" then 0 else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroRootArbitraryWeight.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroRootArbitraryWeight.body := by
  norm_num [rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroRootArbitraryWeight, rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  exact ⟨(0 : ℤ), by simp⟩


-- The integrand's half-integral exponent already puts the varying quadratic
-- off its cut. Expose that square root and the integer power of the second
-- factor to the branch-transfer checker without changing the integrand's value.
private def rootChart : Expr := add rewrite.body (mul (i 0) (mul rootQuad (.pow second order)))

private theorem common_root_chart_defined {I : FieldInterpretation ℂ} {P : PowerExtension I}
    (L : InterpretationLaws I P) {a b c d e m p x : ℂ} {j : ℤ} (hm : m = j)
    (ha : c*d^2 + -1*b*d*e + a*e^2 = 0) (hb : b*e + -2*c*d ≠ 0)
    (hp : m+p = -3*2⁻¹) (hq : P.powDefined (a + b*x + c*x^2) p) :
    I.rootDefined (a + b*x + c*x^2) 2 ∧ e ≠ 0 ∧
      P.powDefined ((b*e + -1*c*d + c*e*x) * (e^2)⁻¹) (-1*m + -1) := by
  have he : e ≠ 0 := by
    intro h
    subst e
    simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at ha hb
    rcases mul_eq_zero.mp ha with hc | hd
    · exact hb (by rw [hc]; ring)
    · have hd' : d = 0 := by by_contra h; exact pow_ne_zero 2 h hd
      exact hb (by rw [hd']; ring)
  have hprod : a+b*x+c*x^2 = (d+e*x)*((b*e + -1*c*d + c*e*x) * (e^2)⁻¹) := by
    field_simp
    linear_combination ha
  have hz := right_ne_zero_of_mul (hprod ▸ L.pow.ne_zero _ _ hq)
  refine ⟨L.root_of_half _ _ (-j-1) hq (by push_cast; rw [← hm]; linear_combination hp), he, ?_⟩
  rw [hm, show -1 * (j : ℂ) + -1 = ((-j-1 : ℤ) : ℂ) by push_cast; ring]
  exact L.pow.int_defined _ _ hz

open Filter Topology in
private theorem common_root_reduction_with_chart {E : HeadInterpretation ℂ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ReductionHoldsForAllExponents (FieldInterpretation.turned E δ) (PowerExtension.turned E δ)
      "x" rewrite.conditions rootChart rewrite.result rewrite.integrals := by
  have H := rewrite_holds (InterpretationLaws.turned_of_pos E h0 h1)
  intro env hc t ht
  have ht' := ht.mono fun v hv => (show DefinedWithPowers _ _ (Function.update env "x" v) rewrite.body ∧ _ from hv).1
  simpa [rootChart, add, mul, i, evalWithPowers] using H env hc t ht'

private def rootChartRule : CalculusRule := { rewrite with body := rootChart }

private theorem rootChartRule_holds_complex : rootChartRule.HoldsForAllExponentsWithHeads [] .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) (by simp [AllHeadsHaveMeaning])
    (fun h => absurd rfl h) (.inl rfl) (fun _ _ _ h0 h1 => common_root_reduction_with_chart h0 h1)

open Filter Topology in
private theorem principal_common_root_reduction (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex []) :
    rewrite.HoldsOnDomain (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex rewrite.varyingVariables)
      (ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex) rewrite.body := by
  let J := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have H := (rootChartRule_holds_complex.2 E hE).2.2
  intro env hc t ht
  have ha := (hc _ List.mem_cons_self).2.2
  have hm := exists_integer_of_int (E := E) (hc (.int (.var "m")) (List.mem_cons_of_mem _ List.mem_cons_self))
  have hp := (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2.2
  have hb := (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2.2
  obtain ⟨j, hj⟩ := hm
  change env "m" = (j : ℂ) at hj
  simp [evalWithPowers, conditions, resultant, add, mul, v, i, inv, L.pow.pow_two, L.pow.pow_neg_one] at ha hp hb
  have pow2 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 2 = z ^ 2 := L.pow.pow_two z
  have powInv (z : ℂ) : (PowerExtension.complexWithHeads E).pow z (-1) = z⁻¹ := L.pow.pow_neg_one z
  have pow2P (z : ℂ) : P.pow z 2 = z ^ 2 := pow2 z
  have powInvP (z : ℂ) : P.pow z (-1) = z⁻¹ := powInv z
  have ht' : ∀ᶠ v in 𝓝 t, HasValueOffCuts J P .complex rewrite.varyingVariables (Function.update env "x" v) rootChart := by
    filter_upwards [ht] with x hx
    simp [rewrite, rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction, HasValueOffCuts,
      Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.closed,
      evalWithPowers, pow2] at hx
    have h := common_root_chart_defined L (a := env "a") (b := env "b") (c := env "c")
      (d := env "d") (e := env "e") (p := env "p") (x := x) hj (by linear_combination ha) (fun h => hb (by linear_combination h))
      (by linear_combination hp) hx.2
    simp [rootChart, rewrite, rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction, HasValueOffCuts,
      rootQuad, quad, second, normFactor, order, add, mul, inv, v, i, Expr.variesWith, Expr.varList,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.closed, evalWithPowers,
      pow2P, powInvP]
    exact ⟨hx, h.1, Or.inl h.2.1, by simpa using h.2.2⟩
  simpa [rootChartRule, rootChart, add, mul, i, evalWithPowers, undefinedOnBranchCutsOf, undefinedAtZerosOf, rewrite, rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using H env hc t ht'

theorem rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight_holds_complex :
    rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.heads .complex := by
  refine ⟨rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight_holds_off_all_cuts.1, fun E hE =>
    ⟨fun h => absurd rfl h, ⟨?_, principal_common_root_reduction E hE⟩⟩⟩
  intro _ _ _ _ e he
  cases he

theorem rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight_holds_complex :
    rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight.heads .complex := by
  refine ⟨rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionDefinedRootWeight_holds_off_all_cuts.1, fun E hE =>
    ⟨fun h => absurd rfl h, ⟨?_, principal_common_root_reduction E hE⟩⟩⟩
  intro _ _ _ _ e he
  cases he

/-- Both rules apply at `x = 2` with a constant square root of `-1`. -/
theorem common_root_weight_principal_instance :
    let env : String → ℂ := fun k => if k = "n" then 1/2 else if k = "m" ∨ k = "a" then 0
      else if k = "p" then -3/2 else if k = "x" then 2 else 1
    (∀ c ∈ rewrite.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      HasValueOffCuts .complex .complex .complex rewrite.varyingVariables env rewrite.body := by
  norm_num [rewrite, conditions, resultant, rootPoint, add, mul, v, i, inv,
    rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction,
    ConditionHoldsWithPrincipalValues, HaveValuesSomewhereOffCuts, evalBodiesOffCuts, PrincipalDomain.complex,
    ArgumentsHaveValuesOffCuts, HasValueOffCuts, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.cpow_natCast,
    Complex.cpow_neg, Complex.cpow_one, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

end OSR.Rubi
