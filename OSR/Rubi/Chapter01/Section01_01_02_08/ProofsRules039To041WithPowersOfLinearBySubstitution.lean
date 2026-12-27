module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution_holds_real_integer_exponents : rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.Holds .real := by
  intro env guards t source
  have H := source.self_of_nhds
  simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at H
  have pos : 0 < t := by tauto
  have sq : (Real.sqrt (t))^2 = t := Real.sq_sqrt pos.le
  have fourth : (Real.sqrt (t))^4 = (t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
  have r0 := (Real.sqrt_pos.mpr pos).ne'
  have nz : (1:ℝ)≠0 := by norm_num
  have residue : 0<((env "a")+((env "b")*((Real.sqrt (t))^4))) := by
    simplifyExpr [sq,fourth]
    tauto
  have cv : ContinuousAt (fun u:ℝ=>((env "a")+((env "b")*(u^4)))) (Real.sqrt (t)) := by fun_prop
  have nearH := cv.tendsto.eventually (eventually_gt_nhds residue)
  constructor
  · intro i mem
    simp only [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution] at eq
      subst g
      simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.substs "x" "I1" t), _
      have eq : substitutedValueAt FieldInterpretation.real env rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.substs "x" "I1" t=(Real.sqrt (t)) := by simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      rw [eq]
      filter_upwards [nearH] with u hu
      simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      exact ⟨le_of_lt hu,hu⟩
  · intro Φ deriv
    have slope := deriv (rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.integrals[0]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at slope
    have dl : HasDerivAt (fun z:ℝ=>z) (1:ℝ) t := by exact hasDerivAt_id t
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t dl
    have hh := (slope.comp t rt).const_mul (2:ℝ)
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',assignmentWithSubstitutedIntegralValues,nz]
    · convert hh using 1
      · funext z
        simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',assignmentWithSubstitutedIntegralValues,Function.comp_def]
      · simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',sq,fourth]
        field_simp [*]

theorem rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution_holds_real_integer_exponents : rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.Holds .real := by
  intro env guards t source
  have H := source.self_of_nhds
  simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at H
  have pos : 0 < (env "e")*t := by tauto
  have sq : (Real.sqrt ((env "e")*t))^2 = (env "e")*t := Real.sq_sqrt pos.le
  have fourth : (Real.sqrt ((env "e")*t))^4 = ((env "e")*t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
  have r0 := (Real.sqrt_pos.mpr pos).ne'
  have nz : (env "e")≠0 := by intro eq;rw [eq,zero_mul] at pos;exact lt_irrefl _ pos
  have residue : (((env "a")*((env "e")^2))+((env "b")*((Real.sqrt ((env "e")*t))^4)))≠0 := by
    simplifyExpr [sq,fourth]
    have nzP : env "a"+env "b"*t^2≠0 := by tauto
    convert mul_ne_zero (pow_ne_zero 2 nz) nzP using 1
    ring
  have cv : ContinuousAt (fun u:ℝ=>(((env "a")*((env "e")^2))+((env "b")*(u^4)))) (Real.sqrt ((env "e")*t)) := by fun_prop
  have nearH := cv.eventually_ne residue
  constructor
  · intro i mem
    simp only [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution] at eq
      subst g
      simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.substs "x" "I1" t), _
      have eq : substitutedValueAt FieldInterpretation.real env rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.substs "x" "I1" t=(Real.sqrt ((env "e")*t)) := by simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      rw [eq]
      filter_upwards [nearH] with u hu
      simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      try dsimp at hu
      exact hu
  · intro Φ deriv
    have slope := deriv (rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.integrals[0]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at slope
    have dl : HasDerivAt (fun z:ℝ=>(env "e")*z) (env "e") t := by simpa using (hasDerivAt_id t).const_mul (env "e")
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t dl
    have hh := (slope.comp t rt).const_mul (2:ℝ)
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',assignmentWithSubstitutedIntegralValues,nz]
    · convert hh using 1
      · funext z
        simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',assignmentWithSubstitutedIntegralValues,Function.comp_def]
      · simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',sq,fourth]
        have nzP : env "a"+env "b"*t^2≠0 := by tauto
        have hscale : env "a"*env "e"^2+env "b"*(env "e"*t)^2 = env "e"^2*(env "a"+env "b"*t^2) := by ring
        rw [hscale]
        field_simp [*]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerPOfAPlusBTimesXSquared
  _root_.OSR.Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared _root_.OSR.Toolkit.variableTimesPowerMOfE _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem Section01_01_02_08.real_root_sq_and_hasDerivAt (u : ℝ) (hu : FieldInterpretation.real.rootDefined u 2)
    (h0 : FieldInterpretation.real.root u 2 ≠ 0) : FieldInterpretation.real.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => FieldInterpretation.real.root w 2) (1 / (2 * FieldInterpretation.real.root u 2)) u := by
  simp only [FieldInterpretation.real] at hu h0 ⊢
  exact ⟨Real.sq_sqrt hu.2, Real.hasDerivAt_sqrt fun h => h0 (by simp [h])⟩

theorem Section01_01_02_08.complex_root_sq_and_hasDerivAt (u : ℂ) (hu : FieldInterpretation.complex.rootDefined u 2)
    (h0 : FieldInterpretation.complex.root u 2 ≠ 0) : FieldInterpretation.complex.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => FieldInterpretation.complex.root w 2) (1 / (2 * FieldInterpretation.complex.root u 2)) u := by
  simp only [FieldInterpretation.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, ComplexFunctions.sqrt])
  exact ⟨Complex.cpow_ofNat_inv_pow _ 2,
    (SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id u) hs).hasDerivAt⟩

theorem Section01_01_02_08.real_eventually_rootDefined_and_root_ne_zero (u : ℝ) (hu : FieldInterpretation.real.rootDefined u 2)
  (h0 : FieldInterpretation.real.root u 2 ≠ 0) :
    ∀ᶠ w in 𝓝 u, FieldInterpretation.real.rootDefined w 2 ∧ FieldInterpretation.real.root w 2 ≠ 0 := by
  simp only [FieldInterpretation.real] at hu h0 ⊢
  have hp : 0 < u := lt_of_le_of_ne hu.2 fun h => h0 (by simp [← h])
  filter_upwards [lt_mem_nhds hp] with w hw
  exact ⟨⟨hu.1, hw.le⟩, (Real.sqrt_pos.2 hw).ne'⟩

theorem Section01_01_02_08.complex_eventually_rootDefined_and_root_ne_zero (u : ℂ) (hu : FieldInterpretation.complex.rootDefined u 2)
    (h0 : FieldInterpretation.complex.root u 2 ≠ 0) :
    ∀ᶠ w in 𝓝 u, FieldInterpretation.complex.rootDefined w 2 ∧ FieldInterpretation.complex.root w 2 ≠ 0 := by
  simp only [FieldInterpretation.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, ComplexFunctions.sqrt])
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hs] with w hw
  exact ⟨⟨hu.1, Or.inl hw⟩, SymbolicDerivative.FnC.sqrt_ne_zero hw⟩

/-- Release #39: the substitution `u = sqrt (e x)`. -/
theorem rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.conditions rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.body
      rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.result rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.integrals rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.substs := by
  intro env _ t hF
  simp [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hR, hD⟩ := hF
  obtain ⟨hR0, hA0⟩ : I.root (e * t) 2 ≠ 0 ∧ a + b * t ^ 2 ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hr2, dr⟩ := root _ hR.self_of_nhds hR0
  have he : e ≠ 0 := fun h => pow_ne_zero 2 hR0 (by rw [hr2, h, zero_mul])
  have h4 : a * e ^ 2 + b * I.root (e * t) 2 ^ 4 = e ^ 2 * (a + b * t ^ 2) := by
    rw [show I.root (e * t) 2 ^ 4 = (I.root (e * t) 2 ^ 2) ^ 2 by ring, hr2]; ring
  have hc : ContinuousAt (fun u : 𝕜 => a * e ^ 2 + b * u ^ 4) (I.root (e * t) 2) := by fun_prop
  have hne := hc.eventually_ne (h4 ▸ mul_ne_zero (pow_ne_zero 2 he) hA0)
  refine ⟨⟨hR, hne.mono fun u h => Or.inl h⟩, fun Φ hΦ => ?_⟩
  have di : HasDerivAt (fun v => e * v) e t := by simpa using (hasDerivAt_id' t).const_mul e
  convert (hΦ.comp t (dr.comp t di)).const_mul 2 using 1
  · rfl
  rw [h4, hr2]
  generalize I.root (e * t) 2 = R at *
  generalize a + b * t ^ 2 = A at *
  field_simp

theorem rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution_holds_real : rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_02_08.real_root_sq_and_hasDerivAt

theorem rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_02_08.complex_root_sq_and_hasDerivAt

/-- Release #41: the substitution `u = sqrt x`. -/
theorem rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u)
    (near : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      ∀ᶠ w in 𝓝 u, I.rootDefined w 2 ∧ I.root w 2 ≠ 0) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.conditions rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.body
      rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.result rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.integrals rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.substs := by
  intro env _ t hF
  simp [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hR, hQ⟩, hD⟩ := hF
  obtain ⟨hR0, hQ0⟩ : I.root t 2 ≠ 0 ∧ I.root (a + b * t ^ 2) 2 ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hr2, dr⟩ := root _ hR.self_of_nhds hR0
  have h4 : a + b * I.root t 2 ^ 4 = a + b * t ^ 2 := by
    rw [show I.root t 2 ^ 4 = (I.root t 2 ^ 2) ^ 2 by ring, hr2]
  have hc : ContinuousAt (fun u : 𝕜 => a + b * u ^ 4) (I.root t 2) := by fun_prop
  have hn := hc.eventually (h4 ▸ near _ hQ.self_of_nhds hQ0)
  refine ⟨⟨hR, hn.mono fun u h => h.1, hn.mono fun u h => Or.inl h.2⟩, fun Φ hΦ => ?_⟩
  convert (hΦ.comp t dr).const_mul 2 using 1
  · rfl
  rw [h4, hr2]
  generalize I.root t 2 = R at *
  generalize I.root (a + b * t ^ 2) 2 = Q at *
  field_simp

theorem rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution_holds_real : rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_02_08.real_root_sq_and_hasDerivAt Section01_01_02_08.real_eventually_rootDefined_and_root_ne_zero

theorem rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_02_08.complex_root_sq_and_hasDerivAt Section01_01_02_08.complex_eventually_rootDefined_and_root_ne_zero

end

end OSR.Rubi
