module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules073To078AndVersion4_16Rules061To066
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AppellF1Calc
import OSR.Toolkit.BinomialClosedFormsOffCut
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LawsWithHeads

@[expose] public noncomputable section

/-! # The reciprocal-scale Appell formula on its argument domain

Use the affine variable `w = c + d*x`. The two Appell arguments are linear
in `w`, and the scalar factors are the ones that normalize `b*x` and `e+f*x`.
The proof does not need the secondary exponents to be nonnegative. It checks
the two Appell cuts separately from the denominator parameter `n+1`.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace ReciprocalAppell

def firstArgument : Expr :=
  .app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))

def determinant : Expr :=
  .app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))

def secondArgument : Expr :=
  .app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
    (.pow determinant (.int (-1)))

def appellCuts : List Expr := [.app2 .sub (.int 1) firstArgument, .app2 .sub (.int 1) secondArgument]

end ReciprocalAppell

open ReciprocalAppell

/-- The printed formula away from its two Appell argument cuts. -/
def rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts : CalculusRule :=
  { rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate with
    id := rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate.id ++ "OffAppellCuts"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:74"
    offCutReal := appellCuts
    offCutComplex := appellCuts
    conditions := [.or (.int (.var "m")) (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0)),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.int 0)),
    .or (.nint (.app2 .add (.var "n") (.int 1))) (.gt (.app2 .add (.var "n") (.int 1)) (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)] }

/-- The registered meaning of the Appell function. -/
def rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads : List HeadSemantics := rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads

/-- The printed formula away from its two Appell argument cuts. -/
def rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate with
    id := rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate.id ++ "OffAppellCuts"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:62"
    offCutReal := appellCuts
    offCutComplex := appellCuts
    conditions := [.or (.int (.var "m")) (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0)),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.int 0)),
    .or (.nint (.app2 .add (.var "n") (.int 1))) (.gt (.app2 .add (.var "n") (.int 1)) (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)] }

/-- The registered meaning of the Appell function. -/
def rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

private theorem at_point (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) (env : String → 𝕜)
    (hcs : ∀ c ∈ rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body)
    (ho : ∀ᶠ v in 𝓝 t, Off (evalWithPowers I P (Function.update env "x" v) firstArgument) ∧
      Off (evalWithPowers I P (Function.update env "x" v) secondArgument)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.result) ∧
    HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.result)
      (evalWithPowers I P (Function.update env "x" t) rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body) t := by
  simp [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate, firstArgument, secondArgument, determinant, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ho ⊢
  generalize env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hm, hp, hN, c0, d0, hD⟩ := hcs
  have b0 := left_ne_zero_of_mul (K.ne_zero _ _ hF.1.1.self_of_nhds)
  have l0 : -(d * (c⁻¹ * b⁻¹)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero d0 (mul_ne_zero (inv_ne_zero c0) (inv_ne_zero b0)))
  have L0 : d * (d * e + -(c * f))⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero hD)
  have hB : ¬IsNonpositiveInteger (n + 1) :=
    hN.elim Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast (H.pos _)
  have hm1 : n + 1 ≠ 0 := fun h => hB ⟨0, by simpa using h⟩
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p2
  have s1 : ∀ v, P.powDefined (b * v) m → _ := fun v hv =>
    H.pow_one_sub_eq_mul_pow_of_int_or_pos K A (z := 1 + d * v * c⁻¹) l0 (hm.imp_right (·.2)) hv (by field_simp; ring)
  have s2 : ∀ v, P.powDefined (e + f * v) p → _ := fun v hv =>
    H.pow_one_sub_eq_mul_pow_of_int_or_pos K A (z := -(f * (c + d * v) * (d * e + -(c * f))⁻¹)) L0 (hp.imp_right (·.2)) hv (by
      linear_combination -(mul_inv_cancel₀ hD))
  obtain ⟨d₁, n₁, e₁⟩ := s1 t p1
  obtain ⟨d₂, n₂, e₂⟩ := s2 t p4
  refine ⟨⟨⟨hF2.mono fun v hv => K.defined_add_one hv, ⟨⟨.inl ⟨b0, c0⟩, d₁⟩, .inl hD, d₂⟩,
    .inl ⟨⟨⟨d0, hm1⟩, n₁⟩, n₂⟩⟩, ⟨.inl c0, .inl hD⟩,
    (ho.1.and ho.2).mono fun v hv => ⟨by ring, hB, .inl hv.1, .inl hv.2⟩⟩, ?_⟩
  have k1 : ∀ v, 1 + d * v * c⁻¹ = c⁻¹ * (c + d * v) := fun v => by field_simp
  have k2 : ∀ v, -(f * (c + d * v) * (d * e + -(c * f))⁻¹) =
      -(f * (d * e + -(c * f))⁻¹) * (c + d * v) := fun v => by ring
  have o₁ := ho.1.self_of_nhds
  have o₂ := ho.2.self_of_nhds
  simp only [k1, k2] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.hasDerivAt_mul_left (b₁ := -m) (b₂ := -p) (w := fun v => c + d * v)
    (y := fun v => P.pow (c + d * v) (n + 1)) (σ := d * (c + d * t)⁻¹ * P.pow (c + d * t) (n + 1))
    hB (.inl o₁) (.inl o₂) ((K.hasDerivAt_affine_pow_div (K.defined_add_one p2)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul d).const_add c) (by field_simp)).mul_const
    ((P.pow (d * (d * e + -(c * f))⁻¹) p)⁻¹ * ((P.pow (-(d * (c⁻¹ * b⁻¹))) m)⁻¹ *
      ((n + 1)⁻¹ * d⁻¹)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one n u0]
  generalize P.pow (d * (d * e + -(c * f))⁻¹) p = L at *
  generalize P.pow (-(d * (c⁻¹ * b⁻¹))) m = M at *
  field_simp

end

private theorem leaves_a_point (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.offCutReal := by
  intro env hcs ⟨t, hF⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have L := (PowerOffCutLaws.real E).scale
  have ht := hF.self_of_nhds
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real]
  simp [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate, appellCuts, firstArgument, secondArgument, determinant,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs ht ⊢
  generalize env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
    env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hm, hp, -, c0, d0, hD⟩ := hcs
  obtain ⟨⟨hX0, hW⟩, -⟩ := ht
  have b0 := left_ne_zero_of_mul (K.ne_zero _ _ hX0)
  obtain ⟨s, hs⟩ := exists_affine_scaled_and_small d0 (K.ne_zero _ _ hW) (-c⁻¹) (f * (d * e + -(c * f))⁻¹)
  have hs' := hs.mono fun x ⟨⟨σ, hσ, hX⟩, h₁, h₂⟩ => by
    have h1 : 0 < 1 - (1 + d * x * c⁻¹) := by
      have hh : (-c⁻¹) * (c + d * x) = -(1 + d * x * c⁻¹) := by field_simp
      linarith
    have h2 : 0 < 1 - -(f * (c + d * x) * (d * e + -(c * f))⁻¹) := by
      ring_nf at h₂ ⊢
      linarith
    have e1 : 1 - (1 + d * x * c⁻¹) = -(d * (c⁻¹ * b⁻¹)) * (b * x) := by field_simp; ring
    have e2 : 1 - -(f * (c + d * x) * (d * e + -(c * f))⁻¹) = d * (d * e + -(c * f))⁻¹ * (e + f * x) := by
      linear_combination -(mul_inv_cancel₀ hD)
    have transfer (l u r : ℝ) (h : (∃ k : ℤ, r = k) ∨ 0 < l) (hu : 0 < l * u) : (PowerExtension.realWithHeads E).powDefined u r :=
      h.elim (fun hk => .inr ⟨right_ne_zero_of_mul hu.ne', hk⟩) fun hl => .inl ((mul_pos_iff_of_pos_left hl).1 hu)
    exact (show (PowerExtension.realWithHeads E).powDefined (b * x) m ∧
        (PowerExtension.realWithHeads E).powDefined (c + d * x) n ∧
        (PowerExtension.realWithHeads E).powDefined (e + f * x) p ∧
        0 < 1 - (1 + d * x * c⁻¹) ∧ 0 < 1 - -(f * (c + d * x) * (d * e + -(c * f))⁻¹) from
      ⟨transfer _ _ _ (hm.imp_right (·.2)) (e1 ▸ h1), hX ▸ L _ _ _ hσ hW, transfer _ _ _ (hp.imp_right (·.2)) (e2 ▸ h2), h1, h2⟩)
  exact ⟨s, ⟨⟨hs'.mono fun _ h => h.1, hs'.mono fun _ h => h.2.1⟩, hs'.mono fun _ h => h.2.2.1⟩,
    ⟨.inl c0, hs'.mono fun _ h => by linarith [h.2.2.2.1]⟩, .inl hD, hs'.mono fun _ h => by simpa only [sub_neg_eq_add] using h.2.2.2.2⟩

private theorem cuts_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t _ e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp only [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, appellCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  all_goals
    simp [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, firstArgument, secondArgument, determinant, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hcs ⊢
    obtain ⟨-, -, -, c0, d0, hD⟩ := hcs
  · refine ⟨.inl c0, .inl ?_⟩
    exact ((HasNonzeroDerivativeNear.var t).const_mul (neg_ne_zero.mpr (mul_ne_zero d0 (inv_ne_zero c0)))).congr (fun x => by ring)
  · refine ⟨.inl hD, ?_⟩
    by_cases hf : env "f" = 0
    · exact .inr (.of_forall fun x => by simp [hf])
    · exact .inl ((((HasNonzeroDerivativeNear.var t).const_mul (mul_ne_zero (mul_ne_zero hf d0) (inv_ne_zero hD))).const_add
        (1 + env "f" * env "c" * (env "d" * env "e" + -(env "c" * env "f"))⁻¹)).congr fun x => by ring)

theorem rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_real : rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_off_cut_of_point rfl rfl (by simp [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, appellCuts]) appellF1_allHeadsHaveMeaning_real leaves_a_point
    fun E hE env hcs t hF ho => at_point (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (AppellF1DerivativeLaws.real (by simp [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm.heads]) hE) env hcs t hF (ho.mono fun _ h =>
        ⟨(sub_pos.mp (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.x = "x" from rfl] using (h (.app2 .sub (.int 1) firstArgument) (by simp [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, appellCuts])).2)), (sub_pos.mp (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.x = "x" from rfl] using (h (.app2 .sub (.int 1) secondArgument) (by simp [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, appellCuts])).2))⟩)

theorem rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_off_all_cuts : rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads .complex :=
  holdsOffAllCutsWithHeads_complex_off_cut_of_point rfl rfl (by simp [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, appellCuts]) appellF1_allHeadsHaveMeaning_complex cuts_thin
    fun E hE env hcs t hF ho => at_point (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (AppellF1DerivativeLaws.complex (by simp [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm.heads]) hE) env hcs t hF (ho.mono fun _ h =>
        ⟨(by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.x = "x" from rfl] using (h (.app2 .sub (.int 1) firstArgument) (by simp [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, appellCuts])).2), (by simpa only [evalWithPowers, Int.cast_one, show rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.x = "x" from rfl] using (h (.app2 .sub (.int 1) secondArgument) (by simp [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, appellCuts])).2)⟩)

theorem rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_complex : rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_off_all_cuts

theorem rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_real :
    rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads .real :=
  rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_real

theorem rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_instance_real :
    let env : String → ℝ := fun s => if s = "d" then -1 else if s = "c" then 2 else if s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body ∧
      (∀ e ∈ rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.offCutReal,
        0 < evalWithPowers .real .real (Function.update env "x" 1) e) := by
  norm_num [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerDerivativeLaws.real.pow_neg_one, FieldInterpretation.real, PowerExtension.real, Function.update, appellCuts, firstArgument, secondArgument, determinant]

theorem rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_instance_real :
    let env : String → ℝ := fun s => if s = "d" then -1 else if s = "c" then 2 else if s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body ∧
      (∀ e ∈ rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.offCutReal,
        0 < evalWithPowers .real .real (Function.update env "x" 1) e) := by
  norm_num [rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerDerivativeLaws.real.pow_neg_one, FieldInterpretation.real, PowerExtension.real, Function.update, appellCuts, firstArgument, secondArgument, determinant]

theorem rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_complex :
    rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.heads .complex :=
  rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_holds_complex

theorem rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_instance_complex :
    let env : String → ℂ := fun s => if s = "d" then -1 else if s = "c" then 2 else if s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body ∧
      (∀ e ∈ rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.offCutComplex,
        evalWithPowers .complex .complex (Function.update env "x" 1) e ∈ Complex.slitPlane) := by
  norm_num [rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerDerivativeLaws.complex.pow_neg_one, FieldInterpretation.complex, PowerExtension.complex, Function.update, appellCuts, firstArgument, secondArgument, determinant, Complex.mem_slitPlane_iff]
  rw [Complex.cpow_neg_one]
  norm_num [Complex.inv_re]

theorem rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts_instance_complex :
    let env : String → ℂ := fun s => if s = "d" then -1 else if s = "c" then 2 else if s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.body ∧
      (∀ e ∈ rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts.offCutComplex,
        evalWithPowers .complex .complex (Function.update env "x" 1) e ∈ Complex.slitPlane) := by
  norm_num [rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerateOffAppellCuts, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerDerivativeLaws.complex.pow_neg_one, FieldInterpretation.complex, PowerExtension.complex, Function.update, appellCuts, firstArgument, secondArgument, determinant, Complex.mem_slitPlane_iff]
  rw [Complex.cpow_neg_one]
  norm_num [Complex.inv_re]

end OSR.Rubi
