module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
public import OSR.Toolkit.ReductionScale
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRules030To051AndVersion4_16Rules002To004
import OSR.Toolkit.ChainRuleSubstitution
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearRootArccosh
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution_holds_real_integer_exponents : rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.Holds .real := by
  apply Toolkit.substitutionHolds_of_chain_rule rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.body (rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.integrals[0]!).2 (rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.substs[0]!).2 (Toolkit.leftFactorOrSelf rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.conditions[0]! ∈ rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.conditions by simp [rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution])
  have g1 := guards _ (show rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.conditions[1]! ∈ rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.conditions by simp [rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution])
  normalise [rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution,Toolkit.leftFactorOrSelf,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0 g1 source ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let A := a+b*t
  let C := c+d*t
  let u := Real.sqrt A
  have posA : 0<A := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.1.self_of_nhds))
  have posC : 0<C := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
  have pb : 0<b := g1
  have su : u^2=A := Real.sq_sqrt posA.le
  let P (y : ℝ) := b*c + -(a*d) + d*y^2
  have rep : P u = b*C := by dsimp [P,C]; rw [su]; dsimp [A]; ring
  have p := Toolkit.eventually_pos_of_continuousAt (f:=P) (t:=u) (by dsimp [P]; fun_prop) (rep ▸ mul_pos pb posC)
  have du := (Toolkit.hasDerivAt_real_linear a b t).sqrt posA.ne'
  have sqb := (Real.sqrt_pos.mpr pb).ne'
  have squ := (Real.sqrt_pos.mpr posA).ne'
  have sqc := (Real.sqrt_pos.mpr posC).ne'
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨pb.le,sqb⟩
  · exact source.1.1
  · exact ⟨p.mono (fun _ hw => hw.le),p.mono (fun _ hw => (Real.sqrt_pos.mpr hw).ne')⟩
  · refine ⟨_,du,?_⟩
    change _ = 2*(√b)⁻¹ * (√(b*c+ -(a*d)+d*u^2))⁻¹ * (b/(2*u))
    change _ = 2*(√b)⁻¹ * (√(P u))⁻¹ * (b/(2*u))
    rw [rep,Real.sqrt_mul pb.le]
    change (√C)⁻¹*u⁻¹ = _
    field_simp [show u≠0 from squ,sqb,sqc]
    clear * - pb
    nlinarith [Real.sq_sqrt pb.le]

/-- Instance: `a = b = d = 1`, `c = 2`, at `x = I`. -/
theorem rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution_holds_complex_integer_exponents : rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.Holds .complex := by
  apply Toolkit.substitutionHolds_of_chain_rule rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.body (rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.integrals[0]!).2 (rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.substs[0]!).2 (Toolkit.leftFactorOrSelf rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.result) (by decide) (by decide)
  intro env guards t source
  have g1 := guards _ (show rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.conditions[1]! ∈ rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution.conditions by simp [rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution])
  normalise [rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution,Toolkit.leftFactorOrSelf,Condition.Holds,Defined,eval,FieldInterpretation.complex,Toolkit.intValue_complex_two] at g1 source ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let A := a + b * t
  let C := c + d * t
  let u := ComplexFunctions.sqrt A
  have hA : A ∈ Complex.slitPlane := source.1.1.self_of_nhds.resolve_right (by
    intro z
    exact source.2.1.self_of_nhds (by simp [A, z, ComplexFunctions.sqrt]))
  have hC : C ∈ Complex.slitPlane := source.1.2.self_of_nhds.resolve_right (by
    intro z
    exact source.2.2.self_of_nhds (by simp [C, z, ComplexFunctions.sqrt]))
  have pb : FieldInterpretation.complex.lt 0 b := ⟨rfl, by simpa using g1.1, by simpa using g1.2⟩
  have hb : b ∈ Complex.slitPlane := .inl pb.2.2
  have b0 := Complex.slitPlane_ne_zero hb
  have hbC : b * C ∈ Complex.slitPlane := by
    have hbim : b.im = 0 := pb.2.1
    rw [Complex.mem_slitPlane_iff] at hC ⊢
    simp only [Complex.mul_re, Complex.mul_im, hbim, zero_mul, sub_zero, add_zero]
    exact hC.imp (mul_pos pb.2.2) (mul_ne_zero pb.2.2.ne')
  let P (y : ℂ) := b * c + -(a * d) + d * y ^ 2
  have rep : P u = b * C := by dsimp only [P, C, u]; rw [Toolkit.complex_sqrt_sq]; dsimp only [A]; ring
  have hp : ∀ᶠ v in 𝓝 u, P v ∈ Complex.slitPlane :=
    (show ContinuousAt P u by dsimp only [P]; fun_prop).preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (rep ▸ hbC))
  have root_eq : ComplexFunctions.sqrt (b * C) = ComplexFunctions.sqrt b * ComplexFunctions.sqrt C :=
    Toolkit.PositiveScaleLaws.complex.root b C pb ⟨Toolkit.intValue_complex_two, .inl hC⟩
  have rne (z : ℂ) (hz : z ∈ Complex.slitPlane) : ComplexFunctions.sqrt z ≠ 0 := fun h =>
    Complex.slitPlane_ne_zero hz (by rw [← Toolkit.complex_sqrt_sq z, h, zero_pow two_ne_zero])
  have du0 : HasDerivAt (fun z : ℂ => a + b * z) b t := by simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have du : HasDerivAt (fun z : ℂ => ComplexFunctions.sqrt (a + b * z)) (b / (2 * u)) t := by
    refine (du0.cpow_const (c := (2 : ℂ)⁻¹) hA).congr_deriv ?_
    change 2⁻¹ * A ^ ((2 : ℂ)⁻¹ - 1) * b = _
    rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hA), Complex.cpow_one]
    change 2⁻¹ * (u / A) * b = _
    rw [← Toolkit.complex_sqrt_sq A]
    have u0 := rne A hA
    change 2⁻¹ * (u / u ^ 2) * b = _
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨.inl hb, rne b hb⟩
  · exact source.1.1
  · exact ⟨hp.mono (fun _ h => .inl h), hp.mono (fun _ h => rne _ h)⟩
  · refine ⟨_, du, ?_⟩
    change _ = 2 * (ComplexFunctions.sqrt b)⁻¹ * (ComplexFunctions.sqrt (P u))⁻¹ * (b / (2 * u))
    rw [rep, root_eq]
    change (ComplexFunctions.sqrt C)⁻¹ * u⁻¹ = _
    have u0 := rne A hA
    have B0 := rne b hb
    have C0 := rne C hC
    field_simp
    rw [Toolkit.complex_sqrt_sq]

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi01_01_01_02Version4_16Rule022OneOverTwoSqrtsOfLinearRewriting_holds_real_integer_exponents : rubi01_01_01_02Version4_16Rule022OneOverTwoSqrtsOfLinearRewriting.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand FieldInterpretation.real
  intro env guards w hw
  have i1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g := guards _ (show rubi01_01_01_02Version4_16Rule022OneOverTwoSqrtsOfLinearRewriting.conditions[0]! ∈ rubi01_01_01_02Version4_16Rule022OneOverTwoSqrtsOfLinearRewriting.conditions by simp [rubi01_01_01_02Version4_16Rule022OneOverTwoSqrtsOfLinearRewriting])
  normalise [rubi01_01_01_02Version4_16Rule022OneOverTwoSqrtsOfLinearRewriting, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  normalise [rubi01_01_01_02Version4_16Rule022OneOverTwoSqrtsOfLinearRewriting, Defined, eval, FieldInterpretation.real, i1, i2] at hw ⊢
  have factor : env "a"*env "c" + -(env "b"*(env "a" + -env "c")*w) + -(env "b"^2*w^2) =
      (env "a"+env "b"*w)*(env "c"+env "d"*w) := by
    have d : env "d" = -env "b" := by linarith
    rw [d]; ring
  rw [factor, Real.sqrt_mul hw.1.1]
  exact ⟨⟨by linarith [mul_nonneg hw.1.1 hw.1.2], mul_ne_zero hw.2.1 hw.2.2⟩, by simp⟩

end

section
open Filter Topology

theorem Section01_01_01_02.hasDerivAt_arcosh_mul_div (a b t : ℝ) (ha : 0 < a) (hu : a < b*t) :
    HasDerivAt (fun z : ℝ => Real.arcosh (b*z/a) / b)
      (1 / (Real.sqrt (a+b*t) * Real.sqrt (-a+b*t))) t := by
  have hb : b ≠ 0 := by intro h; simp [h] at hu; linarith
  have ha0 : a ≠ 0 := ne_of_gt ha
  have h1 : 1 < b*t/a := (lt_div_iff₀ ha).2 (by linarith)
  have hp : 0 < a + b*t := by linarith
  have hq : 0 < -a + b*t := by linarith
  have hr : 0 < (b*t/a)^2 - 1 := by nlinarith
  have hU : 0 < Real.sqrt (a+b*t) := Real.sqrt_pos.2 hp
  have hV : 0 < Real.sqrt (-a+b*t) := Real.sqrt_pos.2 hq
  have hW : 0 < Real.sqrt ((b*t/a)^2-1) := Real.sqrt_pos.2 hr
  have hsq : (a * Real.sqrt ((b*t/a)^2-1))^2 =
      (Real.sqrt (a+b*t) * Real.sqrt (-a+b*t))^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
    field_simp; ring
  have hrad : a * Real.sqrt ((b*t/a)^2-1) = Real.sqrt (a+b*t) * Real.sqrt (-a+b*t) := by
    nlinarith [mul_pos ha hW, mul_pos hU hV]
  have hlin : HasDerivAt (fun z : ℝ => b*z/a) (b/a) t := by
    simpa using ((hasDerivAt_id t).const_mul b).div_const a
  have hval : (Real.sqrt ((b*t/a)^2-1))⁻¹ * (b/a) / b =
      1 / (Real.sqrt (a+b*t) * Real.sqrt (-a+b*t)) := by
    rw [← hrad]
    field_simp [ha0, hb, ne_of_gt hW]
  have h := ((Real.hasDerivAt_arcosh h1).comp t hlin).div_const b
  convert h using 1
  · funext z
    rfl
  · exact hval.symm

end

section
open Filter Topology
open OSR OSR.Calculus

theorem rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm_holds_real_integer_exponents : rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm.conditions rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm.body rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm.result
  intro env hc t hF
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hD (w : ℝ) : Defined FieldInterpretation.real (Function.update env "x" w) rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm.body ↔
      0 ≤ env "a" + env "b" * w ∧ 0 ≤ env "c" + env "d" * w ∧
      Real.sqrt (env "a" + env "b" * w) * Real.sqrt (env "c" + env "d" * w) ≠ 0 := by
    simp [rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm, Toolkit.squareRootExpression, Toolkit.reciprocalExpression, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableX, Toolkit.variableExpression, Defined, eval, FieldInterpretation.real, h2, hm1, Function.update]
    tauto
  have ha : 0 < env "a" := by
    have h := hc (.gt (Toolkit.variableExpression "a") (.int 0)) (by simp [rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.variableExpression] using h
  have hac : env "c" = -env "a" := by
    have h := hc (.eq (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.variableExpression "c")) (.int 0)) (by simp [rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm, Toolkit.sumExpression, Toolkit.variableExpression])
    simp [Condition.Holds, Defined, eval] at h
    linarith
  have hbd : env "d" = env "b" := by
    have h := hc (.eq (Toolkit.sumExpression (Toolkit.variableExpression "b") (Toolkit.productExpression (.int (-1)) (Toolkit.variableExpression "d"))) (.int 0)) (by simp [rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
    simp [Condition.Holds, Defined, eval] at h
    linarith
  have hFpos (w : ℝ) (hFw : Defined FieldInterpretation.real (Function.update env "x" w) rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm.body) :
      env "a" < env "b" * w := by
    have hw := (hD w).1 hFw
    have hne : Real.sqrt (env "c" + env "d" * w) ≠ 0 := (mul_ne_zero_iff.mp hw.2.2).2
    have hp : 0 < env "c" + env "d" * w := by
      by_contra hn
      have hz : env "c" + env "d" * w = 0 := le_antisymm (not_lt.mp hn) hw.2.1
      simp [hz] at hne
    rw [hac, hbd] at hp
    linarith
  have hu : env "a" < env "b" * t := hFpos t hF.self_of_nhds
  have hb : env "b" ≠ 0 := by intro h; simp [h] at hu; linarith
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have hw' := hFpos w hw
    have harg : 1 ≤ env "b" * w / env "a" := le_of_lt ((lt_div_iff₀ ha).2 (by linarith))
    simp [rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm, Toolkit.squareRootExpression, Toolkit.reciprocalExpression, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableX, Toolkit.variableExpression, Defined, eval, FieldInterpretation.real, hm1, Function.update, ha.ne', hb]
    simpa [div_eq_mul_inv] using harg
  · have h := Section01_01_01_02.hasDerivAt_arcosh_mul_div (env "a") (env "b") t ha hu
    simpa [rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm, Toolkit.squareRootExpression, Toolkit.reciprocalExpression, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableX, Toolkit.variableExpression, eval, FieldInterpretation.real, h2, hm1, Function.update, hac, hbd, div_eq_mul_inv] using h

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.2 #11: raising `m` by 1. -/
theorem rubi01_01_01_02Version4_16Rule011TwoLinearPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule011TwoLinearPowersReduction.conditions
      rubi01_01_01_02Version4_16Rule011TwoLinearPowersReduction.body rubi01_01_01_02Version4_16Rule011TwoLinearPowersReduction.result
      rubi01_01_01_02Version4_16Rule011TwoLinearPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Version4_16Rule011TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, hl1, -, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_01_02Version4_16Rule011TwoLinearPowersReduction_holds_real : rubi01_01_01_02Version4_16Rule011TwoLinearPowersReduction.HoldsForAllExponents .real :=
  rubi01_01_01_02Version4_16Rule011TwoLinearPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_02Version4_16Rule011TwoLinearPowersReduction_holds_complex : rubi01_01_01_02Version4_16Rule011TwoLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Version4_16Rule011TwoLinearPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.1.1.2 #12: rewriting as the same integral. -/
theorem rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluated.conditions
      rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluated.body rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluated.result
      rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluated_holds_real : rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluated_holds_complex : rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.1.1.2 #13: rewriting as the same integral. -/
theorem rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluated.conditions
      rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluated.body rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluated.result
      rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluated_holds_real : rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluated_holds_complex : rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.1.1.2 #14: raising `m` by 1. -/
theorem rubi01_01_01_02Version4_16Rule014TwoLinearPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule014TwoLinearPowersReduction.conditions
      rubi01_01_01_02Version4_16Rule014TwoLinearPowersReduction.body rubi01_01_01_02Version4_16Rule014TwoLinearPowersReduction.result
      rubi01_01_01_02Version4_16Rule014TwoLinearPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Version4_16Rule014TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_01_02Version4_16Rule014TwoLinearPowersReduction_holds_real : rubi01_01_01_02Version4_16Rule014TwoLinearPowersReduction.HoldsForAllExponents .real :=
  rubi01_01_01_02Version4_16Rule014TwoLinearPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_02Version4_16Rule014TwoLinearPowersReduction_holds_complex : rubi01_01_01_02Version4_16Rule014TwoLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Version4_16Rule014TwoLinearPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1112r10` with the condition `b ≠ 0`. -/
def rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_02Version4_16Rule010TwoLinearPowersReduction with
    id := rubi01_01_01_02Version4_16Rule010TwoLinearPowersReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .nint (.var "n"),
    .gt (.var "n") (.int 0)] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.2 #10: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate.conditions
      rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate.result
      rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate, rubi01_01_01_02Version4_16Rule010TwoLinearPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, hl1, -, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate_holds_off_all_cuts : rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_02Version4_16Rule010TwoLinearPowersReduction_holds_complex : rubi01_01_01_02Version4_16Rule010TwoLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_02Version4_16Rule010TwoLinearPowersReduction, rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_02Version4_16Rule010TwoLinearPowersReduction_holds_real : rubi01_01_01_02Version4_16Rule010TwoLinearPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_02Version4_16Rule010TwoLinearPowersReduction, rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_02Version4_16Rule010TwoLinearPowersReductionNondegenerate_holds_real.off_all_cuts_real

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Instance: `a = b = d = 1`, `c = -1`, at `x = 2`. -/
theorem rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm_holds_complex :
    rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm.conditions
    rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm.body rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm.result
  have L := InterpretationLaws.complex
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  simp only [Toolkit.squareRootExpression, Toolkit.reciprocalExpression, Toolkit.sumExpression,
    Toolkit.productExpression, Toolkit.variableX, Toolkit.variableExpression] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have rootTwo (u : ℂ) : FieldInterpretation.complex.root u 2 = ComplexFunctions.sqrt u := rfl
  have rootTwoDefined (u : ℂ) : FieldInterpretation.complex.rootDefined u 2 ↔ u ∈ Complex.slitPlane ∨ u = 0 := and_iff_right intValue_complex_two
  have ar (u : ℂ) : FieldInterpretation.complex.fn .arccosh u = ComplexFunctions.arccosh u := rfl
  have ad (u : ℂ) : FieldInterpretation.complex.fnDefined .arccosh u ↔ u - 1 ∈ Complex.slitPlane := Iff.rfl
  simp only [rootTwo, rootTwoDefined, ar, ad, complex_lt_iff, Complex.zero_im, Complex.zero_re, one_mul, true_and, and_true] at hc hF ⊢
  obtain ⟨hac, hbd, aim, arp⟩ := hc
  have ea : (a.re : ℂ) = a := by apply Complex.ext <;> simp [aim]
  have C : c = -a := by linear_combination hac
  have D : d = b := by linear_combination -hbd
  have hF' : ∀ᶠ v in 𝓝 t, a + b * v ∈ Complex.slitPlane ∧ c + d * v ∈ Complex.slitPlane := hF.mono fun v h => by
    refine ⟨h.1.1.resolve_right ?_, h.1.2.resolve_right ?_⟩
    · rw [← complex_sqrt_eq_zero]
      exact left_ne_zero_of_mul h.2
    · rw [← complex_sqrt_eq_zero]
      exact right_ne_zero_of_mul h.2
  have b0 : b ≠ 0 := by
    intro bz
    have hh := hF'.self_of_nhds.2
    rw [D, bz, C, ← ea, zero_mul, add_zero, ← Complex.ofReal_neg, Complex.ofReal_mem_slitPlane] at hh
    exact (not_lt_of_ge (neg_nonpos.2 arp.le)) hh
  have V (v : ℂ) : (1 : ℂ) * (b * v - a) = c + d * v := by rw [C, D]; ring
  have H (v : ℂ) (hv : a + b * v ∈ Complex.slitPlane ∧ c + d * v ∈ Complex.slitPlane) :=
    linear_root_arccosh_slopes (q := 1) arp (by norm_num) b0
      (show (a.re : ℂ) + b * v ∈ Complex.slitPlane by simpa only [ea] using hv.1)
      (show ((1 : ℝ) : ℂ) * (b * v - (a.re : ℂ)) ∈ Complex.slitPlane by simpa only [ea, Complex.ofReal_one, V] using hv.2)
  have ht := (H t hF'.self_of_nhds).2
  dsimp only at ht
  rw [ea, Complex.ofReal_one, V, complex_sqrt_one, mul_one] at ht
  refine ⟨_, _, ht, rfl, ?_⟩
  filter_upwards [hF'] with v hv
  have zc := (H v hv).1
  rw [ea] at zc
  refine ⟨⟨⟨?_, zc⟩, b0⟩, rfl⟩
  rw [← ea]
  exact_mod_cast arp.ne'

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The same cuts as the released formula, with the original nonproportionality guard. -/
def rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm with
  id := rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.id ++ "AwayFromBranchCuts"
  offCutComplex := [.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")),
    .app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)),
    .app2 .add (.int 1) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))))) (.int 2))] }

def rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = 2`, `b = c = d = 1`, at `x = 0`. -/
theorem rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts_holds_off_all_cuts : rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.HoldsOffAllCutsWithHeads rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.heads .complex := by
  refine ⟨by simp [rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.heads, AllHeadsHaveMeaning], fun E e => ?_⟩
  have h := rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts_holds_off_all_cuts.2 E e
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have hc (env : String → ℂ) (h : ∀ c ∈ rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers I P env c) :
      ∀ c ∈ rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers I P env c := by
    simp only [rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts, rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm, rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts, rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at h ⊢
    read_rule at h ⊢
    refine ⟨h.2.1, h.2.2.1, h.2.2.2, fun eq => h.1 ?_⟩
    rw [eq]
    ring
  refine ⟨?_, ?_⟩
  · intro env H
    exact h.1 env (hc env H)
  · intro env H
    exact h.2 env (hc env H)

end OSR.Rubi

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

local notation "sqrtSubst23" => rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution

theorem rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution_holds_of_laws
    [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" (sqrtSubst23).conditions (sqrtSubst23).body (sqrtSubst23).result (sqrtSubst23).integrals (sqrtSubst23).substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable sqrtSubst23))
    (derivative% (ruleForSubstitutedIntegrand sqrtSubst23)) rfl rfl (by decide) fun env hc t hF _ => ?_
  simp only [rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  obtain ⟨⟨hA, hC⟩, hprod⟩ := hF
  have ha := left_ne_zero_of_mul hprod
  have hc' := right_ne_zero_of_mul hprod
  have sa := L.root_sq _ hA
  have sc := L.root_sq _ hC
  have na : a + b * t ≠ 0 := sa ▸ pow_ne_zero 2 ha
  have nc : c + d * t ≠ 0 := sc ▸ pow_ne_zero 2 hc'
  obtain ⟨hb, nb⟩ := L.root_of_pos _ hc.2
  have sb := L.root_sq _ hb
  have rb : I.root b 2 ≠ 0 := fun h => nb (by rw [← sb, h, zero_pow two_ne_zero])
  have e : b * c + -1 * a * d + d * I.root (a + b * t) 2 ^ 2 = b * (c + d * t) := by
    rw [sa]
    ring
  rw [e, S.root _ _ hc.2 hC]
  -- A negative half-power detects definedness of the rescaled square root.
  have hd := S.scale b (c + d * t) (-(2 : 𝕜)⁻¹) (.inr hc.2) nb (L.root_pow _ _ hC nc)
  have hd' := L.root_of_half _ _ 0 hd (by simp)
  refine ⟨⟨hA, na⟩, ⟨⟨hd', mul_ne_zero rb hc'⟩, mul_ne_zero nb nc⟩, ⟨hb, rb⟩, ?_⟩
  generalize I.root (a + b * t) 2 = u at *
  generalize I.root (c + d * t) 2 = v at *
  generalize I.root b 2 = w at *

  rw [← sa, ← sb]
  field_simp

/-- Instance: `a = b = d = 1`, `c = 2`, at `x = 0`. -/
theorem rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution_holds_real :
    (sqrtSubst23).HoldsForAllExponents .real :=
  rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.real .real

/-- Instance: `a = b = d = 1`, `c = 2`, at `x = I`. -/
theorem rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution_holds_complex :
    (sqrtSubst23).HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
