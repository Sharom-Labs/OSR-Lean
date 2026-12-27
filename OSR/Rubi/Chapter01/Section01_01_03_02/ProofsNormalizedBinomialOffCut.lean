module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LogarithmicDerivative

@[expose] public section
noncomputable section

/-! # Complex normalization away from the cut of the normalized binomial -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "originalRule" => rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting
local notation "V₀" => Expr.app2 OSR.BinaryOperation.add (Expr.int 1) (Expr.app2 OSR.BinaryOperation.mul
  (Expr.app2 OSR.BinaryOperation.mul (Expr.var "b") (Expr.pow (Expr.var "x") (Expr.var "n"))) (Expr.pow (Expr.var "a") (Expr.int (-1))))
local notation "U₀" => Expr.app2 OSR.BinaryOperation.add (Expr.var "a") (Expr.app2 OSR.BinaryOperation.mul (Expr.var "b") (Expr.pow (Expr.var "x") (Expr.var "n")))
local notation "U₁" => Expr.pow U₀ (Expr.var "p")
local notation "V₁" => Expr.pow V₀ (Expr.var "p")
local notation "C₀" => Expr.app2 OSR.BinaryOperation.mul U₁ (Expr.pow V₁ (Expr.int (-1)))

/-- Where both powers have values, their logarithmic derivatives agree. -/
private theorem scaled_power_quotient_deriv {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {v : 𝕜 → 𝕜} {a d t p : 𝕜} (ha : a ≠ 0) (hd : HasDerivAt v d t)
    (hu : P.powDefined (a * v t) p) (hv : P.powDefined (v t) p) :
    HasDerivAt (fun x => P.pow (a * v x) p * (P.pow (v x) p)⁻¹) 0 t := by
  have h0 := L.pow.ne_zero _ _ hv
  have hdv := HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt h0 hd
  have hdu : HasLogarithmicDerivativeAsLeftFactorAt (fun x => a * v x) (d * (v t)⁻¹) t :=
    ⟨mul_ne_zero ha h0, (hd.const_mul a).congr_deriv (by field_simp)⟩
  have hh := (hdu.pow L.pow hu (L.alg.ne_zero _ _ hu)).mul (hdv.pow L.pow hv (L.alg.ne_zero _ _ hv)).inv
  simpa only [add_neg_cancel, zero_mul] using hh.deriv

/-- The moving normalized binomial needs its own cut, but not a condition on `p`
or a head for its integer part. -/
def rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingNormalizedQuotient : CalculusRule := { originalRule with
  id := "integration.rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingNormalizedQuotient"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:81"
  result := .app2 .mul C₀ (.var "I1")
  offCutComplex := [V₀]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)] }

def rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingNormalizedQuotient.heads : List HeadSemantics := []

local notation "rule" => rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingNormalizedQuotient

private theorem normalized_quotient_holds (E : HeadInterpretation ℂ) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" (rule).conditions (undefinedOnBranchCutsOf (rule).body [V₀]) (rule).result (rule).integrals := by
  let L := InterpretationLaws.complexWithHeads E
  let P := PowerExtension.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t ht => ?_
  have h := (definedWithPowers_undefinedOnBranchCutsOf_complex (rule).body [V₀]).1
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ht.self_of_nhds)
  have hf := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h.1
  have hv := h.2 V₀ (List.mem_singleton_self _)
  rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at hv
  simp only [rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingNormalizedQuotient,
    rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, List.mem_singleton, forall_eq] at hc hf ⊢
  read_values at hc hf hv ⊢
  obtain ⟨ha, -, -⟩ := hc
  obtain ⟨hm, hn, hp⟩ := hf
  let v := fun x => 1 + env "b" * P.pow x (env "n") * (env "a")⁻¹
  have eq (x : ℂ) : env "a" * v x = env "a" + env "b" * P.pow x (env "n") := by
    dsimp [v]; field_simp
  have hvp : P.powDefined (v t) (env "p") := Or.inl hv.2
  have hv0 := L.alg.ne_zero _ _ hvp
  have hd := (((L.pow.deriv _ _ hn).const_mul (env "b")).mul_const (env "a")⁻¹).const_add (1 : ℂ)
  have hu : P.powDefined (env "a" * v t) (env "p") := by rw [eq]; exact hp
  have hder := scaled_power_quotient_deriv L (v := v) ha hd hu hvp
  simp only [eq] at hder
  refine ⟨⟨hm, ⟨hn, fun _ => ha⟩, hvp⟩, ⟨⟨hn, hp⟩, ⟨⟨hn, fun _ => ha⟩, hvp⟩, fun _ => hv0⟩, hder, ?_⟩
  conv_rhs => rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1,
    evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  read_values
  change P.pow (env "a" + env "b" * P.pow t (env "n")) (env "p") * (P.pow (v t) (env "p"))⁻¹ *
    (P.pow (env "c" * t) (env "m") * P.pow (v t) (env "p")) = _
  change _ = P.pow (env "c" * t) (env "m") * P.pow (env "a" + env "b" * P.pow t (env "n")) (env "p")
  generalize P.pow (v t) (env "p") = Q at hv0 ⊢
  field_simp

theorem rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingNormalizedQuotient_holds_complex :
    (rule).HoldsForAllExponentsWithHeads rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingNormalizedQuotient.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingNormalizedQuotient.heads],
    fun E _ => ⟨?_, normalized_quotient_holds E⟩⟩
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  let L := InterpretationLaws.complexWithHeads E
  let P := PowerExtension.complexWithHeads E
  have cs := L.allConditionsHold_of_conditions_with_heads hc
  simp only [rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingNormalizedQuotient,
    AllConditionsHold, ConditionHolds] at cs
  read_values at cs
  obtain ⟨ha, hb, hn⟩ := cs
  have hpow := hF.mono fun _ h => (definedWithPowers_of_containsSubterm (rule).body
    (e := Expr.pow (Expr.var "x") (Expr.var "n")) (by decide)).1 h
  have hx : ∀ᶠ y in 𝓝 t, P.powDefined y (env "n") := hpow.mono fun y hy => by
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hy
    read_values at h
    exact h
  have hv : ∀ᶠ y in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) P
      (Function.update env "x" y) V₀ := hx.mono fun y hy => by
    read_values
    exact ⟨hy, fun _ => ha⟩
  refine ⟨hv.mono fun _ hy => (L.evalWithPowers_eq_exprValue_and_defined_iff _ V₀).2.2 hy,
    ⟨fun y => env "b" * (env "n" * P.pow y (env "n" - 1)) * (env "a")⁻¹, ?_⟩⟩
  filter_upwards [nhdsWithin_le_nhds hx] with y hy
  have eq : (fun y => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) P
      (Function.update env (rule).x y) V₀) =
      (fun y => 1 + env "b" * P.pow y (env "n") * (env "a")⁻¹) := by
    funext y
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    change exprValue _ P (Function.update env "x" y) V₀ = _
    read_values
  rw [eq]
  refine ⟨(((L.pow.deriv _ _ hy).const_mul _).mul_const _).const_add _, ?_⟩
  exact mul_ne_zero (mul_ne_zero hb (mul_ne_zero hn (L.alg.ne_zero _ _ (by simpa only [Int.cast_neg, Int.cast_one, sub_eq_add_neg] using L.pow.shift_defined _ _ (-1) hy))))
    (inv_ne_zero ha)

end OSR.Rubi
