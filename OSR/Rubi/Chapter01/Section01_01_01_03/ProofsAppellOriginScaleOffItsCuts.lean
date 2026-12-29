module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules073To078AndVersion4_16Rules061To066
public import OSR.Toolkit.AppellF1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BinomialClosedFormsOffCut
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LawsWithHeads

@[expose] public noncomputable section

/-! # The Appell formula expanded from the origin, off its cuts

The intercepts `c,e` normalize the two linear factors. Their slopes
may vanish. The order of the unshifted monomial is limited only by the
Appell denominator; the two secondary orders can be negative integers.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace OriginAppell

def firstArgument : Expr :=
  .app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1)))

def secondArgument : Expr :=
  .app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "x")) (.pow (.var "e") (.int (-1)))

def appellCuts : List Expr := [.app2 .sub (.int 1) firstArgument, .app2 .sub (.int 1) secondArgument]

end OriginAppell

open OriginAppell

/-- The printed formula away from its two Appell argument cuts. -/
def rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts : CalculusRule :=
  { rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate with
    id := rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate.id ++ "OffAppellCuts"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:73"
    offCutReal := appellCuts
    offCutComplex := appellCuts
    conditions := [.or (.int (.var "n")) (.gt (.var "c") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "e") (.int 0)),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0)),
    .ne (.var "c") (.int 0), .ne (.var "e") (.int 0)] }

/-- The registered meaning of the Appell function. -/
def rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads : List HeadSemantics := rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads

/-- The printed formula away from its two Appell argument cuts. -/
def rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate with
    id := rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate.id ++ "OffAppellCuts"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:61"
    offCutReal := appellCuts
    offCutComplex := appellCuts
    conditions := [.or (.int (.var "n")) (.gt (.var "c") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "e") (.int 0)),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0)),
    .ne (.var "c") (.int 0), .ne (.var "e") (.int 0)] }

/-- The registered meaning of the Appell function. -/
def rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem OriginAppell.at_point (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) (env : String → 𝕜)
    (hcs : ∀ c ∈ rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body)
    (ho : ∀ᶠ v in 𝓝 t, Off (evalWithPowers I P (Function.update env "x" v) firstArgument) ∧
      Off (evalWithPowers I P (Function.update env "x" v) secondArgument)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.result) ∧
    HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.result)
      (evalWithPowers I P (Function.update env "x" t) rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body) t := by
  simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate, firstArgument, secondArgument, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ho ⊢
  generalize env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hn, hp, hM, c0, e0⟩ := hcs
  have hB : ¬IsNonpositiveInteger (m + 1) :=
    hM.elim Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast (H.pos _)
  have hm1 : m + 1 ≠ 0 := fun h => hB ⟨0, by simpa using h⟩
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have b0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  have split (c d q v : 𝕜) (c0 : c ≠ 0) (hq : (∃ j : ℤ, q = j) ∨ I.lt 0 c) (hv : P.powDefined (c + d * v) q) :
      P.powDefined c q ∧ P.pow (c + d * v) q = P.pow c q * P.pow (1 - -(d * v * c⁻¹)) q := by
    have h : 1 - -(d * v * c⁻¹) = c⁻¹ * (c + d * v) := by field_simp; ring
    rw [h]
    rcases hq with ⟨k, rfl⟩ | hq
    · exact ⟨K.int_defined _ _ c0, by rw [K.pow_int, K.pow_int, K.pow_int, ← mul_zpow, mul_inv_cancel_left₀ c0]⟩
    · exact (H.split A hq hv).2
  obtain ⟨d₁, e₁⟩ := split c d n t c0 hn hF2.self_of_nhds
  obtain ⟨d₂, e₂⟩ := split e f p t e0 hp hF4.self_of_nhds
  refine ⟨⟨⟨⟨⟨d₁, d₂⟩, hF1.mono fun v hv => K.defined_add_one hv⟩, .inl ⟨b0, hm1⟩⟩,
    ⟨.inl c0, .inl e0⟩, (ho.1.and ho.2).mono fun v hv => ⟨by ring, hB, .inl hv.1, .inl hv.2⟩⟩, ?_⟩
  have key : ∀ d c v : 𝕜, -(d * v * c⁻¹) = -(d * c⁻¹) * v := fun d c v => by ring
  have o₁ := ho.1.self_of_nhds
  have o₂ := ho.2.self_of_nhds
  simp only [key] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.hasDerivAt_mul_left (b₁ := -n) (b₂ := -p) (w := fun v => v) (y := fun v => P.pow (b * v) (m + 1))
    (σ := t⁻¹ * P.pow (b * t) (m + 1)) hB (.inl o₁) (.inl o₂)
    ((K.hasDerivAt_const_mul_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp)) (hasDerivAt_id' t)
    (by field_simp)).mul_const (P.pow c n * P.pow e p * ((m + 1)⁻¹ * b⁻¹))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one m u0]
  field_simp

end

private theorem leaves_a_point (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.offCutReal := by
  intro env hcs ⟨t, hF⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have L := (PowerOffCutLaws.real E).scale
  have ht := hF.self_of_nhds
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real]
  simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate, appellCuts, firstArgument, secondArgument,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs ht ⊢
  generalize env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
    env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hn, hp, -, c0, e0⟩ := hcs
  obtain ⟨⟨hX, -⟩, -⟩ := ht
  have t0 := right_ne_zero_of_mul (K.ne_zero _ _ hX)
  have hs0 : ∃ s : ℝ, ∀ᶠ x in 𝓝 s, (∃ σ : ℝ, 0 < σ ∧ σ * t = x) ∧
      0 < 1 + d * c⁻¹ * x ∧ 0 < 1 + f * e⁻¹ * x := by
    simpa using exists_affine_scaled_and_small (a := 0) (b := 1) (t := t) (by norm_num) (by simpa)
      (d * c⁻¹) (f * e⁻¹)
  obtain ⟨s, hs⟩ := hs0
  have hs' := hs.mono fun x ⟨⟨σ, hσ, hEq⟩, h₁, h₂⟩ => by
    have h1 : 0 < 1 + d * x * c⁻¹ := by simpa [mul_right_comm] using h₁
    have h2 : 0 < 1 + f * x * e⁻¹ := by simpa [mul_right_comm] using h₂
    have e1 : 1 + d * x * c⁻¹ = c⁻¹ * (c + d * x) := by field_simp
    have e2 : 1 + f * x * e⁻¹ = e⁻¹ * (e + f * x) := by field_simp
    have h0 : σ * (b * t) = b * x := by rw [← hEq]; ring
    have transfer (l u r : ℝ) (h : (∃ k : ℤ, r = k) ∨ 0 < l) (hu : 0 < l⁻¹ * u) : (PowerExtension.realWithHeads E).powDefined u r :=
      h.elim (fun hk => .inr ⟨right_ne_zero_of_mul hu.ne', hk⟩) fun hl => .inl ((mul_pos_iff_of_pos_left (inv_pos.2 hl)).1 hu)
    exact (show (PowerExtension.realWithHeads E).powDefined (b * x) m ∧
        (PowerExtension.realWithHeads E).powDefined (c + d * x) n ∧ (PowerExtension.realWithHeads E).powDefined (e + f * x) p ∧
        0 < 1 + d * x * c⁻¹ ∧ 0 < 1 + f * x * e⁻¹ from
      ⟨h0 ▸ L _ _ _ hσ hX, transfer _ _ _ hn (e1 ▸ h1), transfer _ _ _ hp (e2 ▸ h2), h1, h2⟩)
  exact ⟨s, ⟨⟨hs'.mono fun _ h => h.1, hs'.mono fun _ h => h.2.1⟩, hs'.mono fun _ h => h.2.2.1⟩,
    ⟨.inl c0, hs'.mono fun _ h => h.2.2.2.1⟩, .inl e0, hs'.mono fun _ h => h.2.2.2.2⟩

private theorem cuts_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t _ e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have key (d c : ℂ) (c0 : c ≠ 0) : (HasNonzeroDerivativeNear t fun x => 1 + d * x * c⁻¹) ∨
      ∀ᶠ x in 𝓝 t, 1 + d * x * c⁻¹ ∈ Complex.slitPlane := by
    by_cases hd : d = 0
    · exact .inr (.of_forall fun x => by simp [hd])
    · exact .inl ((((HasNonzeroDerivativeNear.var t).const_mul (mul_ne_zero hd (inv_ne_zero c0))).const_add 1).congr fun x => by ring)
  simp only [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, appellCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  all_goals
    simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, firstArgument, secondArgument, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs ⊢
    obtain ⟨-, -, -, c0, e0⟩ := hcs
  · exact ⟨.inl c0, key _ _ c0⟩
  · exact ⟨.inl e0, key _ _ e0⟩

theorem rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_real : rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_off_cut_of_point rfl rfl (by simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, appellCuts]) appellF1_allHeadsHaveMeaning_real leaves_a_point
    fun E hE env hcs t hF ho => OriginAppell.at_point (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (AppellF1DerivativeLaws.real (by simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm.heads]) hE) env hcs t hF (ho.mono fun _ h =>
        ⟨(sub_pos.mp (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.x = "x" from rfl] using (h (.app2 .sub (.int 1) firstArgument) (by simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, appellCuts])).2)), (sub_pos.mp (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.x = "x" from rfl] using (h (.app2 .sub (.int 1) secondArgument) (by simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, appellCuts])).2))⟩)

theorem rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_off_all_cuts : rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads .complex :=
  holdsOffAllCutsWithHeads_complex_off_cut_of_point rfl rfl (by simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, appellCuts]) appellF1_allHeadsHaveMeaning_complex cuts_thin
    fun E hE env hcs t hF ho => OriginAppell.at_point (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (AppellF1DerivativeLaws.complex (by simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm.heads]) hE) env hcs t hF (ho.mono fun _ h =>
        ⟨(by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.x = "x" from rfl] using (h (.app2 .sub (.int 1) firstArgument) (by simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, appellCuts])).2), (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.x = "x" from rfl] using (h (.app2 .sub (.int 1) secondArgument) (by simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, appellCuts])).2)⟩)

theorem rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_complex : rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_off_all_cuts

theorem rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_real :
    rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads .real :=
  rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_real

theorem rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_instance_real :
    let env : String → ℝ := fun s => if s = "d" ∨ s = "f" then 0 else if s = "n" ∨ s = "p" then -1 else 1
    (∀ c ∈ rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body ∧
      (∀ e ∈ rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.offCutReal,
        0 < evalWithPowers .real .real (Function.update env "x" 1) e) := by
  norm_num [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerDerivativeLaws.real.pow_neg_one, FieldInterpretation.real, PowerExtension.real, Function.update, appellCuts, firstArgument, secondArgument]

theorem rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_instance_real :
    let env : String → ℝ := fun s => if s = "d" ∨ s = "f" then 0 else if s = "n" ∨ s = "p" then -1 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body ∧
      (∀ e ∈ rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.offCutReal,
        0 < evalWithPowers .real .real (Function.update env "x" 1) e) := by
  norm_num [rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerDerivativeLaws.real.pow_neg_one, FieldInterpretation.real, PowerExtension.real, Function.update, appellCuts, firstArgument, secondArgument]

theorem rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_complex :
    rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads .complex :=
  rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_complex

theorem rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_instance_complex :
    let env : String → ℂ := fun s => if s = "d" ∨ s = "f" then 0 else if s = "n" ∨ s = "p" then -1 else 1
    (∀ c ∈ rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body ∧
      (∀ e ∈ rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.offCutComplex,
        evalWithPowers .complex .complex (Function.update env "x" 1) e ∈ Complex.slitPlane) := by
  norm_num [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerDerivativeLaws.complex.pow_neg_one, FieldInterpretation.complex, PowerExtension.complex, Function.update, appellCuts, firstArgument, secondArgument, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_instance_complex :
    let env : String → ℂ := fun s => if s = "d" ∨ s = "f" then 0 else if s = "n" ∨ s = "p" then -1 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body ∧
      (∀ e ∈ rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.offCutComplex,
        evalWithPowers .complex .complex (Function.update env "x" 1) e ∈ Complex.slitPlane) := by
  norm_num [rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerDerivativeLaws.complex.pow_neg_one, FieldInterpretation.complex, PowerExtension.complex, Function.update, appellCuts, firstArgument, secondArgument, Complex.mem_slitPlane_iff]

end OSR.Rubi
