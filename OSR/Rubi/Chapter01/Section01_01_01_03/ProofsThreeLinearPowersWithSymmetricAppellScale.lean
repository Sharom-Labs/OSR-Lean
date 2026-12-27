module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules073To078AndVersion4_16Rules061To066
public import OSR.Toolkit.AppellF1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BinomialClosedFormsOffCut
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombination

/-! # Appell primitives with both affine scales inside their powers -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

def rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale : CalculusRule := { rubi01_01_01_03Rule076ThreeLinearPowersClosedForm with
  id := "integration.rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:76"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "p"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))])))
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.or (.nint (.var "n")) (.ge (.var "n") (.int 0))) (.or (.nint (.var "m")) (.eq (.var "d") (.int 0))),
    .or (.or (.nint (.var "n")) (.ge (.var "n") (.int 0))) (.ge (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0)),
    .or (.or (.nint (.var "p")) (.ge (.var "p") (.int 0))) (.or (.nint (.var "m")) (.eq (.var "f") (.int 0))),
    .or (.or (.nint (.var "p")) (.ge (.var "p") (.int 0))) (.ge (.app2 .mul (.var "f") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0)),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

noncomputable def rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.heads : List HeadSemantics := [OSR.Heads.appellF1]

private theorem symmetric_appell_at_point (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) (env : String → 𝕜) (hcs : ∀ c ∈ rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.body)
    (ho : ∀ᶠ v in 𝓝 t, (Off (1 - evalWithPowers I P (Function.update env "x" v) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))) ∨ IsNonpositiveInteger (-env "n")) ∧
      (Off (1 - evalWithPowers I P (Function.update env "x" v) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))) ∨ IsNonpositiveInteger (-env "p"))) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.result)
        (evalWithPowers I P (Function.update env "x" t) rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.body) t := by
  simp [rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale, rubi01_01_01_03Rule076ThreeLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
    I.toInt?_eq, K.pow_neg_one] at hcs hF ho ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨h1, -, -, hp, -, -, h5, b0, hC, hD⟩ := hcs
  have l0 : b * (b * c + -(a * d))⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero hC)
  have L0 : b * (b * e + -(a * f))⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero hD)
  have hB : ¬IsNonpositiveInteger (m + 1) := h5.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) (H.pos _)
  have hm1 : m + 1 ≠ 0 := fun h => hB ⟨0, by simpa using h⟩
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  obtain ⟨d₁, n₁, e₁⟩ := H.pow_one_sub_eq_mul_pow_of_int_or_pos K A (z := -(d * (a + b * t) * (b * c + -(a * d))⁻¹)) l0 (h1.imp_right (·.2)) p2
    (by linear_combination -(mul_inv_cancel₀ hC))
  obtain ⟨d₂, n₂, e₂⟩ := H.pow_one_sub_eq_mul_pow_of_int_or_pos K A (z := -(f * (a + b * t) * (b * e + -(a * f))⁻¹)) L0 (hp.imp_right (·.2)) p4
    (by linear_combination -(mul_inv_cancel₀ hD))
  have o₁ := ho.1.imp_left (·.self_of_nhds)
  have o₂ := ho.2.imp_left (·.self_of_nhds)
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv,
    ⟨⟨.inl hD, d₂⟩, .inl hC, d₁⟩, .inl ⟨⟨⟨b0, n₂⟩, hm1⟩, n₁⟩⟩,
    ⟨.inl hC, .inl hD⟩, ((eventually_or_distrib_right.2 ho.1).and
      (eventually_or_distrib_right.2 ho.2)).mono fun v hv => ⟨by ring, hB, hv.1, hv.2⟩⟩, ?_⟩
  have k : ∀ d D v : 𝕜, -(d * (a + b * v) * D⁻¹) = -(d * D⁻¹) * (a + b * v) := fun d D v => by ring
  simp only [k] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.hasDerivAt_mul_left (b₁ := -n) (b₂ := -p) (w := fun v => a + b * v)
    (y := fun v => P.pow (a + b * v) (m + 1)) (σ := b * (a + b * t)⁻¹ * P.pow (a + b * t) (m + 1))
    hB o₁ o₂ ((K.hasDerivAt_affine_pow_div (K.defined_add_one p1)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul b).const_add a) (by field_simp)).mul_const
    ((b * P.pow (b * (b * e + -(a * f))⁻¹) p * (m + 1) * P.pow (b * (b * c + -(a * d))⁻¹) n)⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by simp only [mul_inv]; ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one m u0]
  generalize P.pow (b * (b * e + -(a * f))⁻¹) p = N at *
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = M at *
  field_simp

theorem rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) (h0 : Off 0) (hr : ∀ r w q : 𝕜, I.lt 0 r → (∀ k : ℤ, ¬q = k) → P.powDefined w q → Off (-(r * w))) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.conditions rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.body rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.result := by
  intro env hcs t hF
  refine symmetric_appell_at_point K A H env hcs t hF (hF.mono fun v hv => ?_)
  simp [rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale, rubi01_01_01_03Rule076ThreeLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, I.toInt?_eq, K.pow_neg_one] at hcs hv ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨h1, h2, h3, hpRatio, h4, h5, -, b0, hC, hD⟩ := hcs
  obtain ⟨⟨p1, p2⟩, p3⟩ := hv
  have aux : ∀ d D : 𝕜, ¬D = 0 → (∀ k : ℤ, ¬m = k) ∨ d = 0 → I.lt 0 (d * D⁻¹) ∨ d = 0 ∨ D = 0 → Off (-(d * (a + b * v) * D⁻¹)) := by
    intro d D hD h6 h7
    rw [show d * (a + b * v) * D⁻¹ = d * D⁻¹ * (a + b * v) by ring]
    rcases h6 with h6 | rfl
    · rcases h7 with h7 | rfl | h7
      · exact hr _ _ m h7 h6 p1
      · simpa using h0
      · exact absurd h7 hD
    · simpa using h0
  constructor
  · by_cases hn : (∀ k : ℤ, ¬n = k) ∨ I.lt 0 n ∨ n = 0
    · exact (AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (mul_ne_zero b0 (inv_ne_zero hC))
        (H.exponent_not_int_and_pos_or_eq_natCast (h1.imp_right (·.2)) hn) p2 (by linear_combination -(mul_inv_cancel₀ hC))).1
    · exact .inl (aux d _ hC (h2.resolve_left hn) (h3.resolve_left hn).2)
  · by_cases hp : (∀ k : ℤ, ¬p = k) ∨ I.lt 0 p ∨ p = 0
    · exact (AppellF1DerivativeLaws.pow_one_sub_eq_mul_pow K H A (mul_ne_zero b0 (inv_ne_zero hD))
        (H.exponent_not_int_and_pos_or_eq_natCast (hpRatio.imp_right (·.2)) hp) p3 (by linear_combination -(mul_inv_cancel₀ hD))).1
    · exact .inl (aux f _ hD (h4.resolve_left hp) (h5.resolve_left hp).2)

theorem rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale_holds_real : rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.heads .real :=
  ⟨appellF1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (AppellF1DerivativeLaws.real (by simp [rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.heads]) hE) one_pos fun r w q h1 h2 h3 => by
      have h4 : 0 < r := h1
      linarith [mul_pos h4 (h3.resolve_right fun h => h.2.elim h2)]⟩

theorem rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale_holds_off_all_cuts : rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.heads .complex :=
  ⟨appellF1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (AppellF1DerivativeLaws.complex (by simp [rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.heads]) hE) (by simp) fun r w q h1 h2 h3 =>
      one_sub_neg_mul_mem_slitPlane (by simpa [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, and_comm] using h1)
        (h3.resolve_right fun h => h.2.elim h2)⟩

theorem rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale_holds_complex : rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.heads .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale_holds_off_all_cuts

def rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormSymmetricAppellScale : CalculusRule := { rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm with
  id := "integration.rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormSymmetricAppellScale"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:64"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "p"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))])))
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.or (.nint (.var "n")) (.ge (.var "n") (.int 0))) (.or (.nint (.var "m")) (.eq (.var "d") (.int 0))),
    .or (.or (.nint (.var "n")) (.ge (.var "n") (.int 0))) (.ge (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0)),
    .or (.or (.nint (.var "p")) (.ge (.var "p") (.int 0))) (.or (.nint (.var "m")) (.eq (.var "f") (.int 0))),
    .or (.or (.nint (.var "p")) (.ge (.var "p") (.int 0))) (.ge (.app2 .mul (.var "f") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0)),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

noncomputable def rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormSymmetricAppellScale.heads : List HeadSemantics := [OSR.Heads.appellF1]

theorem rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormSymmetricAppellScale_holds_real :
    rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormSymmetricAppellScale.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormSymmetricAppellScale.heads .real :=
  rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale_holds_real

theorem rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormSymmetricAppellScale_holds_complex :
    rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormSymmetricAppellScale.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormSymmetricAppellScale.heads .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale_holds_off_all_cuts

example :
    let env : String → ℝ := fun k => if k = "a" then 0 else if k = "m" ∨ k = "p" then 1 / 2 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.conditions ∧
      TermIsDefined .real .real env rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale.body := by
  norm_num [rubi01_01_01_03Rule076ThreeLinearPowersClosedFormSymmetricAppellScale, rubi01_01_01_03Rule076ThreeLinearPowersClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

example :
    let env : String → ℝ := fun k => if k = "a" then 0 else if k = "m" ∨ k = "p" then 1 / 2 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormSymmetricAppellScale.conditions ∧
      TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormSymmetricAppellScale.body := by
  norm_num [rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormSymmetricAppellScale, rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

end OSR.Rubi
