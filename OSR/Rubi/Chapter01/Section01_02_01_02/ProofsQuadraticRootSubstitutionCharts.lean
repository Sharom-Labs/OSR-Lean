module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules084To128WithRootsOfQuadraticAndGeneralForms
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Two complex square-root coordinates for quadratic radicals -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace QuadraticRadicalCharts

def base (k : ℤ) : Expr := .app2 .mul (.int k) (.var "x")
def inverse (k : ℤ) : Expr := .app2 .mul (.int k) (.pow (.var "x") (.int 2))
def transformed (k : ℤ) : Expr :=
  let u := inverse k
  .app2 .mul (.app2 .mul (.pow u (.var "m")) (.var "x"))
    (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") u))
      (.app2 .mul (.var "c") (.pow u (.int 2)))) (.int 2)) (.int (-1)))

private def chart (k : ℤ) : CalculusRule := {
  rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution with
  result := .app2 .mul (.int (2*k)) (.var "I1")
  integrals := [("I1", transformed k)]
  substs := [("I1", .app2 .root (base k) (.int 2))]
  offCutComplex := [base k]
  conditions := [] }

private theorem chart_holds (k : ℤ) (hk : k = 1 ∨ k = -1) :
    (chart k).HoldsOffAllCutsWithHeads [] .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning]) (fun E => ?_) fun E => ?_
  have scale0 : (k : ℂ) ≠ 0 := by rcases hk with rfl | rfl <;> norm_num
  · refine branchCutsAreThin_of_varying_bases fun env _ t _ _ e he => ?_
    obtain rfl : e = base k := List.mem_singleton.1 he
    exact ⟨.of_forall fun _ => by simp [base, TermIsDefined],
      ((HasNonzeroDerivativeNear.var t).const_mul scale0).congr fun x => by
        simp [base, exprValue, Function.update_self]⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  let s := (k : ℂ)
  have s0 : s ≠ 0 := by rcases hk with rfl | rfl <;> norm_num [s]
  have ss (z : ℂ) : s * (s * z) = z := by rcases hk with rfl | rfl <;> norm_num [s]
  refine L.substitution_holds_with_locally_constant_factor _ (by rcases hk with rfl | rfl <;> decide)
    (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_)
    fun env _ t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [chart, rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution] at hF ⊢
  have hcut : ∀ᶠ z in 𝓝 t, s*z ∈ Complex.slitPlane := hF.mono fun z hz => by
    simpa only [base, exprValue, Function.update_self, s] using hz.2
  have hRoots : ∀ᶠ z in 𝓝 t, I.rootDefined (s*z) 2 ∧ s*z ≠ 0 := hcut.mono fun z hz => ⟨rootDefined_complex_of_mem_slitPlane E hz, Complex.slitPlane_ne_zero hz⟩
  refine ⟨2*s, fun z => s * 2⁻¹ * (I.root (s*z) 2)⁻¹, ?_⟩
  filter_upwards [hF, hcut, hRoots, hRoots.eventually_nhds] with z ⟨hz, _⟩ hsl hR hRN
  have hLin : HasStrictDerivAt (fun z => s*z) s z := by
    simpa only [mul_one, id_eq] using (hasStrictDerivAt_id z).const_mul s
  have hder := hasStrictDerivAt_root_of_eventually_defined Q hRN hLin s0
  have h0 := L.root_ne_zero hR.1 (Complex.slitPlane_ne_zero hsl)
  have hsq : s * (I.root (s*z) 2)^2 = z := by rw [Q.sq _ hR.1, ss]
  simp only [base, inverse, transformed]
  read_rule at hz ⊢
  dsimp only [I, s] at hsq
  rw [hsq]
  refine ⟨⟨hR.1, hder, mul_ne_zero (mul_ne_zero s0 (by norm_num)) (inv_ne_zero h0)⟩,
    by push_cast; rfl, hz, ?_⟩
  have hss : s * s = 1 := by simpa only [mul_one] using ss 1
  have hInv : I.root (s*z) 2 * (I.root (s*z) 2)⁻¹ = 1 := mul_inv_cancel₀ h0
  let V := P.pow z (env "m")
  let W := (I.root (env "a" + env "b"*z + env "c"*z^2) 2)⁻¹
  let y := I.root (s*z) 2
  change V*W = 2*s*(V*y*W*(s*2⁻¹*y⁻¹))
  calc
    V*W = V*W*(s*s)*(y*y⁻¹) := by rw [hss, show y*y⁻¹ = 1 from hInv, mul_one, mul_one]
    _ = 2*s*(V*y*W*(s*2⁻¹*y⁻¹)) := by ring

end QuadraticRadicalCharts

/-- Use the principal square root of `x` where `x` is off its cut. -/
def rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionPositiveRootChart : CalculusRule := { rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution with
  id := "integration.rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionPositiveRootChart"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:89"
  result := .app2 .mul (.int 2) (.var "I1")
  integrals := [("I1", QuadraticRadicalCharts.transformed (1))]
  substs := [("I1", .app2 .root (QuadraticRadicalCharts.base (1)) (.int 2))]
  offCutComplex := [QuadraticRadicalCharts.base (1)]
  conditions := [] }

def rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionPositiveRootChart.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionPositiveRootChart_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionPositiveRootChart.heads rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionPositiveRootChart .complex := .of_off_all_cuts (by decide) <|
  QuadraticRadicalCharts.chart_holds (1) (Or.inl rfl)

example :
    let env : String → ℂ := fun k => if k = "x" then 2 else if k = "m" then 2 else if k = "a" then 1 else 0
    DefinedWithPowers .complex .complex env (undefinedOnBranchCutsOf rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionPositiveRootChart.body rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionPositiveRootChart.offCutComplex) := by
  norm_num [rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionPositiveRootChart, rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution, QuadraticRadicalCharts.base, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    undefinedOnBranchCutsOf, Complex.cpow_natCast, ComplexFunctions.sqrt, Complex.mem_slitPlane_iff,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im]

/-- Use the principal square root of `-x` to cover the negative real ray. -/
def rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionNegativeRootChart : CalculusRule := { rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution with
  id := "integration.rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionNegativeRootChart"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:89"
  result := .app2 .mul (.int (-2)) (.var "I1")
  integrals := [("I1", QuadraticRadicalCharts.transformed (-1))]
  substs := [("I1", .app2 .root (QuadraticRadicalCharts.base (-1)) (.int 2))]
  offCutComplex := [QuadraticRadicalCharts.base (-1)]
  conditions := [] }

def rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionNegativeRootChart.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionNegativeRootChart_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionNegativeRootChart.heads rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionNegativeRootChart .complex := .of_off_all_cuts (by decide) <|
  QuadraticRadicalCharts.chart_holds (-1) (Or.inr rfl)

example :
    let env : String → ℂ := fun k => if k = "x" then -2 else if k = "m" then 2 else if k = "a" then 1 else 0
    DefinedWithPowers .complex .complex env (undefinedOnBranchCutsOf rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionNegativeRootChart.body rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionNegativeRootChart.offCutComplex) := by
  norm_num [rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionNegativeRootChart, rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution, QuadraticRadicalCharts.base, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    undefinedOnBranchCutsOf, Complex.cpow_natCast, ComplexFunctions.sqrt, Complex.mem_slitPlane_iff,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im]
  exact ⟨2, by norm_num⟩

end OSR.Rubi
