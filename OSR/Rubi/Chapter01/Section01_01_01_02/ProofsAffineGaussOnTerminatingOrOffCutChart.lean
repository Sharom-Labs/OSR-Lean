module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules044To049AndVersion4_16Rules030To031
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Gauss primitives with written coefficient and parameter restrictions

The Gauss argument can lie on the cut when the first parameter terminates the series.
The rising parameter still needs to avoid nonpositive integers.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The product rule when the written Gauss derivative exists by either route. -/
private theorem hasDerivAt_factor_mul_on_gauss_domain
    (H : Hypergeometric2F1DerivativeLaws I P F Off) {a b c p t ρ : 𝕜}
    {y z : 𝕜 → 𝕜} (hb : ¬IsNonpositiveInteger b) (hc : c = b + 1)
    (hp : p = -a) (hdom : Off (z t) ∨ IsNonpositiveInteger a)
    (hy : HasDerivAt y (b * ρ * y t) t) (hz : HasDerivAt z (ρ * z t) t) :
    HasDerivAt (fun v => y v * F a b c (z v)) (b * ρ * y t * P.pow (1 - z t) p) t := by
  subst hc hp
  obtain ⟨F', h1, h2⟩ := H.deriv a b (z t) hb hdom
  refine (hy.fun_mul (h1.comp t hz)).congr_deriv ?_
  simp only [Function.comp]
  linear_combination ρ * y t * h2

/-- The Gauss chart without coefficient and order selectors. -/
def rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss : CalculusRule := { rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate with
  id := "integration.rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:27"
  conditions := [.or (.nint (.var "n")) (.gt (.var "n") (.int (-1))),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .or (.nint (.var "m")) (.ge (.var "m") (.int 0))] }

/-- The original Gauss head. -/
noncomputable def rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss.heads : List HeadSemantics := rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate.heads

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (hOrder : ∀ k : ℕ, ¬I.lt (-1) ((-(k : ℤ) - 1 : ℤ) : 𝕜))
    (hNat : ∀ k : ℤ, I.lt 0 (k : 𝕜) → 0 ≤ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss.conditions rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss.body rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss.result := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨hn, hscale, hB0, hC0, hD0, hm⟩ := hcs
  have hl : I.lt 0 (-(d * (c⁻¹ * b⁻¹))) := hscale.2
  have hb : b ≠ 0 := by tauto
  have hc : c ≠ 0 := by tauto
  have hd : d ≠ 0 := by tauto
  have hB : ¬IsNonpositiveInteger (n + 1) := by
    rintro ⟨k, hk⟩
    have eqn : n = (-(k : ℤ) - 1 : ℤ) := by push_cast; linear_combination hk
    rcases hn with h | h
    · exact h _ eqn
    · rw [eqn] at h
      exact hOrder k h
  have hn1 : n + 1 ≠ 0 := fun hz => hB ⟨0, by simpa using hz⟩
  have e1 : ∀ v, 1 - (1 + d * v * c⁻¹) = -(d * (c⁻¹ * b⁻¹)) * (b * v) := fun v => by
    field_simp; ring
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have u0 := K.ne_zero _ _ p2
  have domain : ∀ v, P.powDefined (b * v) m →
      Off (1 + d * v * c⁻¹) ∨ IsNonpositiveInteger (-m) := fun v hv => by
    by_cases hi : ∃ k : ℤ, m = k
    · obtain ⟨k, rfl⟩ := hi
      have hn : 0 ≤ k := by
        rcases hm with hn | hg
        · exact (hn k rfl).elim
        · exact hg.elim (hNat k) (fun hz => le_of_eq (Int.cast_eq_zero.mp hz).symm)
      refine .inr ⟨k.toNat, ?_⟩
      rw [show ((k.toNat : ℕ) : 𝕜) = ((k.toNat : ℤ) : 𝕜) by push_cast; rfl,
        Int.toNat_of_nonneg hn]
    · refine .inl ?_
      have h := H.off _ _ (H.scale _ _ _ hl hv) fun k hk => hi ⟨k, hk⟩
      rwa [← e1, sub_sub_cancel] at h
  obtain ⟨d1, e2⟩ := A.mul_base _ (b * t) m (Or.inr hl) (H.scale _ _ _ hl p1) p1
  have hL := A.ne_zero _ _ d1
  refine ⟨⟨⟨hF2.mono fun v hv => K.defined_add_one hv, ⟨.inl ⟨hb, hc⟩, d1⟩,
    .inl ⟨⟨hd, hn1⟩, hL⟩⟩, .inl hc,
    hF1.mono fun v hv => .inl ⟨by ring, hB, domain v hv⟩⟩, ?_⟩
  have h := (hasDerivAt_factor_mul_on_gauss_domain H (a := -m) (b := n + 1) (c := n + 2) (p := m) (ρ := d * (c + d * t)⁻¹)
    (y := fun v => P.pow (c + d * v) (n + 1)) (z := fun v => 1 + d * v * c⁻¹) hB (by ring) (by ring)
    (domain t p1) ((K.hasDerivAt_affine_pow_div (K.defined_add_one p2)).congr_deriv (by field_simp))
    ((((hasDerivAt_id' t).const_mul d).mul_const c⁻¹).const_add 1 |>.congr_deriv (by
      field_simp))).const_mul
      ((P.pow (-(d * (c⁻¹ * b⁻¹))) m)⁻¹ * ((n + 1)⁻¹ * d⁻¹))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [e1, e2, K.pow_add_one n u0]
  generalize P.pow (-(d * (c⁻¹ * b⁻¹))) m = L at *
  field_simp

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss_holds_real : rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss.heads .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss.heads, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate.heads, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm.heads]) hE)
    (fun k h => by
      change (-1 : ℝ) < ((-(k : ℤ) - 1 : ℤ) : ℝ) at h
      exact (by omega : ¬(-1 : ℤ) < -(k : ℤ) - 1) (by exact_mod_cast h))
    (fun k h => by
      change (0 : ℝ) < (k : ℝ) at h
      exact le_of_lt (by exact_mod_cast h))⟩

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss_holds_complex : rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss.heads, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate.heads, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm.heads]) hE)
    (fun k h => by
      obtain ⟨-, h⟩ := h
      simp at h
      exact (not_lt_of_ge (Nat.cast_nonneg k)) h)
    (fun k h => by
      obtain ⟨-, -, h⟩ := h
      exact le_of_lt (by exact_mod_cast (show (0 : ℝ) < k by simpa using h)))⟩

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss_instance_real :
    let env : String → ℝ := fun k => if k = "n" then 0 else if k = "m" then 1 else if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1/2) rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss.body := by
  norm_num [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss_instance_complex :
    let env : String → ℂ := fun k => if k = "n" then 0 else if k = "m" then 1 else if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1/2) rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss.body := by
  norm_num [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithTerminatingOrOffCutGauss, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

end OSR.Rubi
