module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_01.StatedRules004To007
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_06.Lemmas
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ExponentialBase
import OSR.Toolkit.IncompleteGammaPowers
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! Real shifted-power gamma antiderivatives, including positive integral orders. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def affineExponentialGammaDivisors : List Condition :=
  [.ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.var "g") (.int 0), .ne (.var "F") (.int 1)]

def affineExponentialGammaResult : Expr :=
  let mul := Expr.app2 .mul
  let add := Expr.app2 .add
  let c := Expr.var "c"
  let d := Expr.var "d"
  let f := Expr.var "f"
  let g := Expr.var "g"
  let F := Expr.var "F"
  let u := add c (mul d (.var "x"))
  let w := mul (mul (mul (mul (.int (-1)) f) g) (.app1 .ln F)) (.pow d (.int (-1)))
  let z := mul w u
  let q := add (.var "m") (.int 1)
  let A := Expr.pow F (mul g (add (.var "e") (mul (mul (mul (.int (-1)) c) f) (.pow d (.int (-1))))))
  let ratio := mul (.pow u q) (.pow (.pow z q) (.int (-1)))
  mul (mul (mul (mul (.int (-1)) A) (.pow d (.int (-1)))) ratio)
    (.head ⟨"rubi1", "Gamma"⟩ (.args [q, z]))

/-- Keep the written divisors and the real incomplete gamma domain, without splitting powers. -/
def rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor : CalculusRule := { rubi02_01Rule005LinearPowerTimesExpClosedForm with
  id := "integration.rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor"
  result := affineExponentialGammaResult
  conditions :=
    [.or (.int (.var "m")) (.gt (.int 0)
      (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app1 .ln (.var "F")))
        (.pow (.var "d") (.int (-1))))),
     .or (.ge (.var "m") (.int 0)) (.nint (.var "m"))] ++ affineExponentialGammaDivisors
  offCutComplex := [] }

noncomputable def rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor.heads : List HeadSemantics := rubi02_01Rule005LinearPowerTimesExpClosedForm.heads

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜} {Off : 𝕜 → Prop}

private theorem rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor_local (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG)
    (env : String → 𝕜) (hcs : ∀ c ∈ affineExponentialGammaDivisors, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hOff : ∀ z, Off z → P.powDefined z (env "m" + 1) ∧ z ∈ DG (env "m" + 1))
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_01Rule007LinearPowerTimesExpClosedForm.body ∧
      ∀ e ∈ rubi02_01Rule007LinearPowerTimesExpClosedForm.offCutComplex, DefinedWithPowers I P (Function.update env "x" v) e ∧
        Off (evalWithPowers I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor.result)
        (evalWithPowers I P (Function.update env "x" t) rubi02_01Rule007LinearPowerTimesExpClosedForm.body) t := by
  simp [rubi02_01Rule007LinearPowerTimesExpClosedForm, rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor, rubi02_01Rule005LinearPowerTimesExpClosedForm, affineExponentialGammaDivisors, affineExponentialGammaResult, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gc.head, gc.dom, I.toInt?_eq,
    K.pow_neg_one, -eventually_and] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "F" = F, env "g" = g, env "e" = e, env "f" =
      f at *
  obtain ⟨hd, hf, hg, h1⟩ := hcs
  obtain ⟨hl, hX⟩ := B.lnDefined_of_exponent_deriv_ne_zero ((hasDerivAt_const_add_const_mul_id e f t).const_mul g) (mul_ne_zero hg hf)
    (hF.mono fun v h => h.1.2)
  have hL := B.ln_ne _ hl h1
  have hA := (hX (g * (e + -(c * f * d⁻¹)))).1
  have hW : -(f * g * I.ln F * d⁻¹) ≠ 0 := by simp [hf, hg, hL, hd]
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h4 := hOff _ h.2.2
    have h5 : P.powDefined (c + d * v) (m + 1) := by simpa using K.shift_defined _ m 1 h.1.1
    simp [h4, h5, hA, hd, hl, A.ne_zero _ _ h4.1]
  have hz := hOff _ hF.self_of_nhds.2.2
  have hu := K.ne_zero _ _ hF.self_of_nhds.1.1
  have H := hasDerivAt_mul_pow_neg_mul_incompleteGamma gp K A (linear_pow_succ_eq_and_hasDerivAt K hF.self_of_nhds.1.1).2
    (((hasDerivAt_const_add_const_mul_id c d t).const_mul (f * g * I.ln F * d⁻¹)).fun_neg) hz.2
    hz.1 (by rw [(linear_pow_succ_eq_and_hasDerivAt K hF.self_of_nhds.1.1).1]; ring)
  refine ((H.const_mul (-(P.pow F (g * (e + -(c * f * d⁻¹))) * d⁻¹))).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun x => by ring)
  · have hE : I.exp (I.ln F * (g * (e + f * t))) = I.exp (I.ln F * (g * (e + -(c * f * d⁻¹)))) *
        I.exp (- -(f * g * I.ln F * d⁻¹ * (c + d * t))) := by
      rw [← C.exp_add]
      congr 1
      field_simp
      ring
    rw [(hX _).2, (hX _).2, hE, (linear_pow_succ_eq_and_hasDerivAt K hF.self_of_nhds.1.1).1]
    field_simp
end

theorem rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor.heads
    rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor.heads, rubi02_01Rule005LinearPowerTimesExpClosedForm.heads, Heads.incompleteGamma],
    fun E hE env hcs t hF => rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor_local (Off := fun z : ℝ => z ≠ 0 ∧ (0 < z ∨ ∃ k : ℤ, env "m" = k ∧ 0 ≤ (k : ℝ))) (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (TrigAndExpLaws.realWithHeads E) (ExponentialBaseLaws.real E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor.heads, rubi02_01Rule005LinearPowerTimesExpClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E) env
      (fun c h => hcs c (by
        simp only [rubi02_01Rule007LinearPowerTimesExpClosedForm, rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor, List.mem_append, List.mem_cons, List.not_mem_nil] at h ⊢
        tauto)) t (by
        intro z hz
        rcases hz.2 with hp | ⟨k, hk, hk0⟩
        · exact ⟨.inl hp, .inl hp⟩
        · rw [hk]
          have K := PowerDerivativeLaws.realWithHeads E
          have hEq : (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) := by push_cast; rfl
          refine ⟨hEq ▸ K.int_defined _ _ hz.1, ?_⟩
          rw [hEq]
          exact mem_realIncompleteGammaDomain_of_pos_int (k + 1) (by push_cast; linarith) z
          ) (by
        simp [rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor, rubi02_01Rule007LinearPowerTimesExpClosedForm, rubi02_01Rule005LinearPowerTimesExpClosedForm, affineExponentialGammaDivisors, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.realWithHeads E).pow_neg_one,
          (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq, -eventually_and] at hcs hF ⊢
        obtain ⟨hc1, hc2, hd, hf, hg, hOne⟩ := hcs
        have B := ExponentialBaseLaws.real E
        have K := PowerDerivativeLaws.realWithHeads E
        have hX := B.lnDefined_of_exponent_deriv_ne_zero
          ((hasDerivAt_const_add_const_mul_id (env "e") (env "f") t).const_mul (env "g"))
          (mul_ne_zero hg hf) (hF.mono fun v h => h.2)
        have hl := hX.1
        have hlog := B.ln_ne _ hl hOne
        refine hF.mono fun v h => ⟨h, ⟨hl, .inl hd⟩, ?_, ?_⟩
        · simp [hf, hg, hd, hlog, K.ne_zero _ _ h.1]
        · by_cases hi : ∃ k : ℤ, env "m" = k
          · obtain ⟨k, hk⟩ := hi
            have hp := hc2.resolve_right (fun h => h k hk)
            rw [hk] at hp
            have hpk : (0 : ℝ) ≤ (k : ℝ) := hp.elim le_of_lt fun e => e.ge
            exact .inr ⟨k, hk, by exact_mod_cast hpk⟩
          · have hp := (hc1.resolve_left hi).2
            have hu : 0 < env "c" + env "d" * v := h.1.resolve_right fun h => hi h.2
            exact .inl (mul_neg_of_neg_of_pos hp hu))⟩

/-- Off the varying gamma argument's complex cut, no test on the exponent is needed. -/
def rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactorOffCut : CalculusRule := { rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor with
  id := "integration.rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactorOffCut"
  conditions := affineExponentialGammaDivisors
  offCutComplex := rubi02_01Rule007LinearPowerTimesExpClosedForm.offCutComplex }

noncomputable def rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactorOffCut.heads : List HeadSemantics := rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor.heads

theorem rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactorOffCut_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactorOffCut.heads rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactorOffCut .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["g"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactorOffCut.heads, rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor.heads, rubi02_01Rule005LinearPowerTimesExpClosedForm.heads, Heads.incompleteGamma], fun E hE =>
    ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactorOffCut, rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor, rubi02_01Rule007LinearPowerTimesExpClosedForm, rubi02_01Rule005LinearPowerTimesExpClosedForm, affineExponentialGammaDivisors, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and] at hcs hF ⊢
      obtain ⟨hd, hf, hg, h1⟩ := hcs
      obtain ⟨hl, -⟩ := (ExponentialBaseLaws.complex E).lnDefined_of_exponent_deriv_ne_zero ((hasDerivAt_const_add_const_mul_id (env "e") (env "f") t).const_mul
        (env "g")) (mul_ne_zero hg hf) (hF.mono fun v h => h.2)
      have hL := (ExponentialBaseLaws.complex E).ln_ne _ hl h1
      exact ⟨⟨hl, .inl hd⟩, ((((HasNonzeroDerivativeNear.var t).const_mul hd).const_add (env "c")).const_mul
        (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hf hg) (mul_ne_zero hL (inv_ne_zero hd))))).congr
          fun v => by ring⟩,
    antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane (fun env hc t hF =>
        rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor_local (PowerDerivativeLaws.complexWithHeads E)
          (PowerAlgebraLaws.complex_with_heads E) (TrigAndExpLaws.complexWithHeads E)
          (ExponentialBaseLaws.complex E)
          (Section08_06.IncompleteGammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactorOffCut.heads, rubi02_01Rule005LinearPowerTimesExpClosedFormWithUnsplitGammaPrefactor.heads, rubi02_01Rule005LinearPowerTimesExpClosedForm.heads])))
          (Section08_06.IncompleteGammaPowerLaws.complex E) env hc t (fun _ h => ⟨.inl h, .inl h⟩) hF)⟩⟩

end OSR.Rubi
