module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules058To068
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.IntegralFunctionsAffine

@[expose] public section
noncomputable section

/-! # Terminating Gauss primitives for complex exponential binomials

For `₂F₁(-p, β; β+1; z)`, termination makes the function a polynomial in `z`, including on the
usual cut. The written scalar inverses must still exist, and `β` must avoid the nonpositive
integers. No power is split across a branch: the normalization uses the integer power law.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def terminatingExpBinomialConditions : List Condition :=
  let first := Expr.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))
  let rate := Expr.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))
  let beta := Expr.app2 .mul first (.pow rate (.int (-1)))
  [.int (.var "p"), .ge (.var "p") (.int 0),
    .or (.nint beta) (.gt beta (.int 0)), .ne (.var "a") (.int 0)]

/-- A terminating Gauss function does not require an argument cut. -/
def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtTerminatingOrder : CalculusRule := { rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate with
  id := "integration.rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtTerminatingOrder"
  legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:51"
  offCutComplex := []
  conditions := terminatingExpBinomialConditions }

noncomputable def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtTerminatingOrder.heads : List HeadSemantics := rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm.heads

private theorem exp_affine_hasDerivAt {F e c d t : ℂ} (hF : F ≠ 0) :
    HasDerivAt (fun x : ℂ => F ^ (e * (c + d * x)))
      ((d * e * Complex.log F) * F ^ (e * (c + d * t))) t := by
  simp only [Complex.cpow_def_of_ne_zero hF]
  exact (((hasDerivAt_const_add_const_mul_id c d t).const_mul e).const_mul (Complex.log F)).cexp.congr_deriv (by ring)

/-- The lower parameter guard is exact, and an argument on the cut requires termination. -/
private theorem terminating_exp_gauss_domain {p β z : ℂ} :
    Hypergeometric2F1Domain (fun z : ℂ => 1 - z ∈ Complex.slitPlane) (-p) β (β + 1) z ↔
      ¬ IsNonpositiveInteger β ∧ (1 - z ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-p)) := by
  constructor
  · rintro (⟨-, hβ, hz⟩ | ⟨he, ha, hz⟩)
    · exact ⟨hβ, hz⟩
    · have h : β = -p := add_right_cancel he
      simpa [h] using And.intro ha hz
  · exact fun ⟨hβ, hz⟩ => .inl ⟨rfl, hβ, hz⟩

theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtTerminatingOrder_holds_complex :
    rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtTerminatingOrder.HoldsForAllExponentsWithHeads rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtTerminatingOrder.heads .complex := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => ⟨fun h => (h rfl).elim, fun _ _ _ _ _ h => (List.not_mem_nil h).elim, ?_⟩⟩
  intro env hcs t hF
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have H : Hypergeometric2F1DerivativeLaws I P hypergeometric2F1 (fun z => 1 - z ∈ Complex.slitPlane) :=
    .complex (by simp [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtTerminatingOrder.heads, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm.heads]) hE
  have hHead : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] = hypergeometric2F1 a b c z := H.head
  have hDom : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
      Hypergeometric2F1Domain (fun z : ℂ => 1 - z ∈ Complex.slitPlane) a b c z := H.dom
  simp [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtTerminatingOrder, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate,
    terminatingExpBinomialConditions, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, undefinedOnBranchCutsOf, undefinedAtZerosOf,
    evalWithPowers, evalArgumentsWithPowers, hHead, hDom, Complex.cpow_neg_one,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    intValue?_neg_one_complex, Function.update, -eventually_and,
    -mul_inv_rev] at hcs hF ⊢
  generalize env "G" = G, env "h" = h, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "F" = F, env "e" = e, env "c" = c, env "d" = d,
    env "p" = p at *
  obtain ⟨⟨j, hj⟩, hp, hq, ha⟩ := hcs
  have hpj := (intValue?_eq_some_iff _ _).1 hj
  let ρ := d * e * Complex.log F
  let σ := g * h * Complex.log G
  let β := σ * ρ⁻¹
  have hρ : ρ ≠ 0 := by
    obtain ⟨-, -, ⟨hd, he⟩, hlog⟩ := hq.elim And.left And.left
    exact mul_ne_zero (mul_ne_zero hd he) hlog
  have hβ : ¬ IsNonpositiveInteger β := by
    rcases hq with ⟨-, hq⟩ | ⟨-, hq⟩
    · exact Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast
        (fun k hk => hq k ((intValue?_eq_some_iff _ _).2 hk))
    · apply (PowerOffCutLaws.complex E).pos β
      simpa [β, ρ, σ, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, -mul_inv_rev] using hq
  have hσ : σ ≠ 0 := fun h => hβ ⟨0, by simp [β, h]⟩
  have hσβ : σ = β * ρ := by dsimp [β]; field_simp
  have hj0 : 0 ≤ j := by
    have hp' : 0 ≤ p.re := hp.elim (fun h => h.2.le) (fun h => by simp [h])
    rw [hpj, Complex.intCast_re] at hp'
    exact_mod_cast hp'
  have htop : IsNonpositiveInteger (-p) := by
    refine ⟨j.toNat, ?_⟩
    rw [hpj, show (j.toNat : ℂ) = j by exact_mod_cast Int.toNat_of_nonneg hj0]
  let y := fun v : ℂ => G ^ (h * (f + g * v))
  let z := fun v : ℂ => -(b * a⁻¹ * F ^ (e * (c + d * v)))
  have hdom v : Hypergeometric2F1Domain (fun z : ℂ => 1 - z ∈ Complex.slitPlane) (-p) β (β + 1) (z v) :=
    terminating_exp_gauss_domain.2 ⟨hβ, .inr htop⟩
  have ebase v : a + b * F ^ (e * (c + d * v)) = a * (1 - z v) := by
    dsimp [z]; field_simp; ring
  have hpMul v : (a + b * F ^ (e * (c + d * v))) ^ p = a ^ p * (1 - z v) ^ p := by
    rw [ebase, hpj]; simp only [Complex.cpow_intCast, mul_zpow]
  have dy : HasDerivAt y (β * ρ * y t) t := by
    rw [← hσβ]
    exact exp_affine_hasDerivAt hF.self_of_nhds.1
  have dz : HasDerivAt z (ρ * z t) t :=
    ((exp_affine_hasDerivAt hF.self_of_nhds.2.1).const_mul (b * a⁻¹)).fun_neg.congr_deriv (by dsimp [ρ, z]; ring)
  obtain ⟨w, hw, hrel⟩ := H.deriv (-p) β (z t) hβ (.inr htop)
  change z t * w + β * hypergeometric2F1 (-p) β (β + 1) (z t) = β * (1 - z t) ^ (- -p) at hrel
  rw [neg_neg] at hrel
  have main := (dy.fun_mul (hw.comp t dz)).congr_deriv (g' := σ * y t * (1 - z t) ^ p) (by
    simp only [Function.comp_apply]; rw [hσβ]; linear_combination ρ * y t * hrel)
  refine ⟨hF.mono fun v hnear => ?_, ?_⟩
  ·
    have ⟨⟨hg, hh⟩, hlG⟩ : (g ≠ 0 ∧ h ≠ 0) ∧ Complex.log G ≠ 0 := by simpa [σ] using hσ
    have ⟨⟨hd, he⟩, hlF⟩ : (d ≠ 0 ∧ e ≠ 0) ∧ Complex.log F ≠ 0 := by simpa [ρ] using hρ
    simpa [β, ρ, σ, z, ha, hnear.1, hnear.2.1, hg, hh, hd, he, hlG, hlF, hpj] using hdom v
  refine ((main.const_mul (a ^ p * σ⁻¹)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [hpMul]; change _ = y t * _; field_simp
  · dsimp [β, ρ, σ, y, z, Function.comp]; ring

/-- This instance evaluates the written Gauss function at `z = 2` with `p = β = 2`. -/
theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtTerminatingOrder_instance_complex :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k ∈ ["b", "F", "G", "g", "p"] then 2
      else if k ∈ ["c", "f", "x"] then 0 else 1
    let r := rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtTerminatingOrder
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex ["x"] env r.body ∧
    env "g" * env "h" * Complex.log (env "G") * (env "d" * env "e" * Complex.log (env "F"))⁻¹ = 2 ∧
    (2 : ℂ) = -(env "b" * (env "a")⁻¹ * (env "F") ^ (env "e" * (env "c" + env "d" * env "x"))) := by
  have hlog : Complex.log (2 : ℂ) ≠ 0 := by
    intro hz
    have h := Complex.exp_log (show (2 : ℂ) ≠ 0 by norm_num)
    rw [hz, Complex.exp_zero] at h
    norm_num at h
  have twoInt : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  norm_num [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtTerminatingOrder,
    rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate, terminatingExpBinomialConditions,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed,
    PrincipalDomain.complex, FieldInterpretation.complex, PowerExtension.complex, evalWithPowers, Complex.cpow_neg_one,
    intValue?_neg_one_complex, twoInt, hlog, Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im]

end OSR.Rubi
