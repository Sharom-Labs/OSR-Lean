module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedMonomialRoot
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules014To055AndUnreleasedRule065AndVersion4_16Rules050To051
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MonomialTower
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantFactor
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.3.1: substitution of a root of a monomial

Rules with `y = (c x^q)^(1/q)`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_03_01Rule053BinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "q" ≠ 0 ∧ (∀ v, P.powDefined v (env "q") → P.powDefined (env "c" * P.pow v (env "q")) (env "n") → P.powDefined (env "c" * P.pow v (env "q")) (env "q")⁻¹) ∧
      (∃ k : ℤ, env "n" * env "q" = k)) :
    SubstitutionHoldsForAllExponents I P "x" cs rubi01_01_03_01Rule053BinomialPowerSubstitution.body rubi01_01_03_01Rule053BinomialPowerSubstitution.result rubi01_01_03_01Rule053BinomialPowerSubstitution.integrals rubi01_01_03_01Rule053BinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  have hs := hs env hc
  simp only [rubi01_01_03_01Rule053BinomialPowerSubstitution] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hF hs ⊢
  obtain ⟨q0, hn, ⟨k, hk⟩⟩ := hs
  simp only [one_mul]
  have hx : ∀ {p v : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id _) h
  have hY : ∀ v, P.powDefined v q → P.powDefined (c * P.pow v q) n → P.powDefined (c * P.pow v q) q⁻¹ ∧ c * P.pow v q ≠ 0 ∧
      HasStrictDerivAt (fun w => P.pow (c * P.pow w q) q⁻¹) (P.pow (c * P.pow v q) q⁻¹ * v⁻¹) v ∧
      P.powDefined (P.pow (c * P.pow v q) q⁻¹) (n * q) ∧ P.pow (P.pow (c * P.pow v q) q⁻¹) (n * q) = P.pow (c * P.pow v q) n := by
    intro v h1 h2
    have u0 := L.pow.ne_zero _ _ h2
    have v0 := L.pow.ne_zero _ _ h1
    have h3 : P.powDefined (c * P.pow v q) q⁻¹ := hn v h1 h2
    refine ⟨h3, u0, (hasStrictDerivAt_powerExtension_comp L.pow ((hx h1).const_mul c) h3).congr_deriv ?_, ?_, ?_⟩
    · have c0 := left_ne_zero_of_mul u0
      have V0 := right_ne_zero_of_mul u0
      generalize P.pow (c * P.pow v q) q⁻¹ = Y
      generalize P.pow v q = V at V0 ⊢
      field_simp
    · rw [hk]; exact L.pow.int_defined _ _ (L.alg.ne_zero _ _ h3)
    · rw [hk, L.pow.pow_int, ← (L.alg.mul_int _ _ k h3).2, ← hk]; congr 1; field_simp
  have hcst : ∀ᶠ v in 𝓝 t, HasDerivAt (fun w => w * (P.pow (c * P.pow w q) q⁻¹)⁻¹) 0 v := by
    filter_upwards [hF] with v ⟨⟨h1, h2⟩, _⟩
    obtain ⟨h3, u0, hd, _⟩ := hY v h1 h2
    have v0 := L.pow.ne_zero _ _ h1
    have Y0 := L.alg.ne_zero _ _ h3
    refine ((hasDerivAt_id v).mul (hd.hasDerivAt.inv Y0)).congr_deriv ?_
    simp only [id, Pi.inv_apply]
    field_simp
    ring
  refine ⟨t * (P.pow (c * P.pow t q) q⁻¹)⁻¹, fun v => P.pow (c * P.pow v q) q⁻¹ * v⁻¹, ?_⟩
  filter_upwards [hF, eventually_const_of_hasDerivAt_zero hcst] with v ⟨⟨h1, h2⟩, h4⟩ hC
  obtain ⟨h3, u0, hd, e1, e2⟩ := hY v h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have Y0 := L.alg.ne_zero _ _ h3
  rw [← hC, e2]
  refine ⟨⟨⟨h1, q0, .inr h3⟩, hd, mul_ne_zero Y0 (inv_ne_zero v0)⟩, ⟨⟨⟨h1, q0, .inr h3⟩, Y0⟩, rfl⟩, ⟨.inr e1, h4⟩, ?_⟩
  generalize P.pow (c * P.pow v q) q⁻¹ = Y at Y0 ⊢
  field_simp

theorem rubi01_01_03_01Rule053BinomialPowerSubstitution_holds_real : rubi01_01_03_01Rule053BinomialPowerSubstitution.HoldsForAllExponents .real := by
  refine rubi01_01_03_01Rule053BinomialPowerSubstitution_holds_of_laws InterpretationLaws.real fun env hc => ?_
  simp only [rubi01_01_03_01Rule053BinomialPowerSubstitution] at hc
  read_rule at hc
  exact ⟨hc.2.2, fun v _ h => by simpa using NonintegerPowerImpliesAllPowers.real (env "q")⁻¹ h hc.2.1, hc.1⟩

theorem rubi01_01_03_01Rule053BinomialPowerSubstitution_holds_complex : rubi01_01_03_01Rule053BinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine rubi01_01_03_01Rule053BinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex fun env hc => ?_
  simp only [rubi01_01_03_01Rule053BinomialPowerSubstitution] at hc
  read_rule at hc
  exact ⟨hc.2.2, fun v _ h => by simpa using NonintegerPowerImpliesAllPowers.complex (env "q")⁻¹ h hc.2.1, hc.1⟩

theorem rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "q" ≠ 0 ∧ (∀ v, P.powDefined v (env "q") → P.powDefined (env "c" * P.pow v (env "q")) (env "n") → P.powDefined (env "c" * P.pow v (env "q")) (env "q")⁻¹) ∧
      (∃ k : ℤ, env "n" * env "q" = k)) :
    SubstitutionHoldsForAllExponents I P "x" cs rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.body rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.result rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.integrals rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  have hs := hs env hc
  simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hF hs ⊢
  obtain ⟨q0, hn, ⟨k, hk⟩⟩ := hs
  simp only [one_mul]
  have hx : ∀ {p v : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id _) h
  have hY : ∀ v, P.powDefined v q → P.powDefined (c * P.pow v q) n → P.powDefined (c * P.pow v q) q⁻¹ ∧ c * P.pow v q ≠ 0 ∧
      HasStrictDerivAt (fun w => P.pow (c * P.pow w q) q⁻¹) (P.pow (c * P.pow v q) q⁻¹ * v⁻¹) v ∧
      P.powDefined (P.pow (c * P.pow v q) q⁻¹) (n * q) ∧ P.pow (P.pow (c * P.pow v q) q⁻¹) (n * q) = P.pow (c * P.pow v q) n := by
    intro v h1 h2
    have u0 := L.pow.ne_zero _ _ h2
    have v0 := L.pow.ne_zero _ _ h1
    have h3 : P.powDefined (c * P.pow v q) q⁻¹ := hn v h1 h2
    refine ⟨h3, u0, (hasStrictDerivAt_powerExtension_comp L.pow ((hx h1).const_mul c) h3).congr_deriv ?_, ?_, ?_⟩
    · have c0 := left_ne_zero_of_mul u0
      have V0 := right_ne_zero_of_mul u0
      generalize P.pow (c * P.pow v q) q⁻¹ = Y
      generalize P.pow v q = V at V0 ⊢
      field_simp
    · rw [hk]; exact L.pow.int_defined _ _ (L.alg.ne_zero _ _ h3)
    · rw [hk, L.pow.pow_int, ← (L.alg.mul_int _ _ k h3).2, ← hk]; congr 1; field_simp
  have hcst : ∀ᶠ v in 𝓝 t, HasDerivAt (fun w => w * (P.pow (c * P.pow w q) q⁻¹)⁻¹) 0 v := by
    filter_upwards [hF] with v ⟨⟨h1, h2⟩, _⟩
    obtain ⟨h3, u0, hd, _⟩ := hY v h1 h2
    have v0 := L.pow.ne_zero _ _ h1
    have Y0 := L.alg.ne_zero _ _ h3
    refine ((hasDerivAt_id v).mul (hd.hasDerivAt.inv Y0)).congr_deriv ?_
    simp only [id, Pi.inv_apply]
    field_simp
    ring
  refine ⟨t * (P.pow (c * P.pow t q) q⁻¹)⁻¹, fun v => P.pow (c * P.pow v q) q⁻¹ * v⁻¹, ?_⟩
  filter_upwards [hF, eventually_const_of_hasDerivAt_zero hcst] with v ⟨⟨h1, h2⟩, h4⟩ hC
  obtain ⟨h3, u0, hd, e1, e2⟩ := hY v h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have Y0 := L.alg.ne_zero _ _ h3
  rw [← hC, e2]
  refine ⟨⟨⟨h1, q0, .inr h3⟩, hd, mul_ne_zero Y0 (inv_ne_zero v0)⟩, ⟨⟨⟨h1, q0, .inr h3⟩, Y0⟩, rfl⟩, ⟨.inr e1, h4⟩, ?_⟩
  generalize P.pow (c * P.pow v q) q⁻¹ = Y at Y0 ⊢
  field_simp

theorem rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution_holds_real : rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.HoldsForAllExponents .real := by
  refine rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution_holds_of_laws InterpretationLaws.real fun env hc => ?_
  simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution] at hc
  read_rule at hc
  exact ⟨hc.2.2, fun v _ h => by simpa using NonintegerPowerImpliesAllPowers.real (env "q")⁻¹ h hc.2.1, hc.1⟩

theorem rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution_holds_complex : rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex fun env hc => ?_
  simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution] at hc
  read_rule at hc
  exact ⟨hc.2.2, fun v _ h => by simpa using NonintegerPowerImpliesAllPowers.complex (env "q")⁻¹ h hc.2.1, hc.1⟩

theorem rubi01_01_03_01Rule055BinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 ∧ env "q" ≠ 0 ∧ ∀ v, P.powDefined v (env "q") →
      P.powDefined (env "c" * P.pow v (env "q")) (env "n") → P.powDefined (env "c") (env "n") ∧
      P.powDefined (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹ ∧
      P.powDefined (P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹)
        (env "n" * env "q") ∧
      P.pow (P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹)
        (env "n" * env "q") = P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) :
    SubstitutionHoldsForAllExponents I P "x" cs rubi01_01_03_01Rule055BinomialPowerSubstitution.body rubi01_01_03_01Rule055BinomialPowerSubstitution.result rubi01_01_03_01Rule055BinomialPowerSubstitution.integrals rubi01_01_03_01Rule055BinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  have hs := hs env hc
  simp only [rubi01_01_03_01Rule055BinomialPowerSubstitution] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hF hs ⊢
  obtain ⟨n0, q0, hs⟩ := hs
  have hx : ∀ {p v : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id _) h
  have nq0 := mul_ne_zero n0 q0
  have hY : ∀ v, P.powDefined v q → P.powDefined (c * P.pow v q) n →
      HasStrictDerivAt (fun w => P.pow (P.pow (c * P.pow w q) n * (P.pow c n)⁻¹) (n * q)⁻¹) (P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ * v⁻¹) v ∧ P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ ≠ 0 := by
    intro v h1 h2
    obtain ⟨h3, h4, -⟩ := hs v h1 h2
    have u0 := L.pow.ne_zero _ _ h2
    have v0 := L.pow.ne_zero _ _ h1
    refine ⟨(hasStrictDerivAt_powerExtension_comp L.pow ((hasStrictDerivAt_powerExtension_comp L.pow ((hx h1).const_mul c) h2).mul_const (P.pow c n)⁻¹) h4).congr_deriv ?_, L.alg.ne_zero _ _ h4⟩
    have c0 := left_ne_zero_of_mul u0
    have V0 := right_ne_zero_of_mul u0
    have C0 := L.alg.ne_zero _ _ h3
    have X0 := L.alg.ne_zero _ _ h2
    generalize P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ = Y
    generalize P.pow (c * P.pow v q) n = X at X0 ⊢
    generalize P.pow v q = V at V0 ⊢
    generalize P.pow c n = K at C0 ⊢
    field_simp
  have hcst : ∀ᶠ v in 𝓝 t, HasDerivAt (fun w => w * (P.pow (P.pow (c * P.pow w q) n * (P.pow c n)⁻¹) (n * q)⁻¹)⁻¹) 0 v := by
    filter_upwards [hF] with v ⟨⟨h1, h2⟩, _⟩
    obtain ⟨hd, Y0⟩ := hY v h1 h2
    have v0 := L.pow.ne_zero _ _ h1
    refine ((hasDerivAt_id v).mul (hd.hasDerivAt.inv Y0)).congr_deriv ?_
    simp only [id, Pi.inv_apply]
    field_simp
    ring
  refine ⟨t * (P.pow (P.pow (c * P.pow t q) n * (P.pow c n)⁻¹) (n * q)⁻¹)⁻¹, fun v => P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ * v⁻¹, ?_⟩
  filter_upwards [hF, eventually_const_of_hasDerivAt_zero hcst] with v ⟨⟨h1, h2⟩, h4⟩ hC
  obtain ⟨hd, Y0⟩ := hY v h1 h2
  obtain ⟨h3, h5, h6, h7⟩ := hs v h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have C0 := L.alg.ne_zero _ _ h3
  have e1 : b * P.pow c n * (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) = b * P.pow (c * P.pow v q) n := by
    generalize P.pow (c * P.pow v q) n = X
    field_simp
  rw [← hC, h7, e1]
  refine ⟨⟨⟨⟨⟨h1, h2⟩, h3, C0⟩, nq0, .inr h5⟩, hd, mul_ne_zero Y0 (inv_ne_zero v0)⟩, ⟨⟨⟨⟨⟨h1, h2⟩, h3, C0⟩, nq0, .inr h5⟩, Y0⟩, rfl⟩, ⟨⟨h3, .inr h6⟩, h4⟩, ?_⟩
  generalize P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ = Y at Y0 ⊢
  field_simp

theorem rubi01_01_03_01Rule055BinomialPowerSubstitution_holds_real : rubi01_01_03_01Rule055BinomialPowerSubstitution.HoldsForAllExponents .real := by
  refine rubi01_01_03_01Rule055BinomialPowerSubstitution_holds_of_laws InterpretationLaws.real fun env hc => ?_
  simp only [rubi01_01_03_01Rule055BinomialPowerSubstitution] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hn, c0, q0⟩ := hc
  have n0 : n ≠ 0 := fun h => hn ⟨0, by simp [h]⟩
  refine ⟨n0, q0, fun v h1 h2 => ?_⟩
  have u0 := h2.resolve_right fun h => hn h.2
  have w0 : 0 < PowerExtension.real.pow (c * PowerExtension.real.pow v q) n * (PowerExtension.real.pow c n)⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos u0 _) (inv_pos.2 (Real.rpow_pos_of_pos c0 _))
  have T := PowersOfPowerMultiplyAt.real w0 (n * q)⁻¹ (n * q)
  refine ⟨.inl c0, .inl w0, T.1, T.2.trans ?_⟩
  rw [inv_mul_cancel₀ (mul_ne_zero n0 q0)]; exact Real.rpow_one _

/-- Instance: `a=b=c=q=1`, `n=1/2`, at `x=1`. -/
theorem rubi01_01_03_01Rule055BinomialPowerSubstitutionSmallExponents_holds_real : rubi01_01_03_01Rule055BinomialPowerSubstitutionSmallExponents.HoldsForAllExponents .real := by
  refine rubi01_01_03_01Rule055BinomialPowerSubstitution_holds_of_laws InterpretationLaws.real fun env hc => ?_
  simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionSmallExponents] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hn, c0, q0, -, -, -, -⟩ := hc
  have n0 : n ≠ 0 := fun h => hn ⟨0, by simp [h]⟩
  refine ⟨n0, q0, fun v h1 h2 => ?_⟩
  have u0 := h2.resolve_right fun h => hn h.2
  have w0 : 0 < PowerExtension.real.pow (c * PowerExtension.real.pow v q) n * (PowerExtension.real.pow c n)⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos u0 _) (inv_pos.2 (Real.rpow_pos_of_pos c0 _))
  have T := PowersOfPowerMultiplyAt.real w0 (n * q)⁻¹ (n * q)
  refine ⟨.inl c0, .inl w0, T.1, T.2.trans ?_⟩
  rw [inv_mul_cancel₀ (mul_ne_zero n0 q0)]; exact Real.rpow_one _

theorem rubi01_01_03_01Rule055BinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_01_03_01Rule055BinomialPowerSubstitutionSmallExponents.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine rubi01_01_03_01Rule055BinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex fun env hc => ?_
  simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionSmallExponents] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hn, c0, q0, h1, h2, h3, h4⟩ := hc
  have n0 : n ≠ 0 := fun h => hn ⟨0, by simp [h]⟩
  obtain ⟨r, rfl, hr⟩ := exists_real_eq_and_abs_le_one_of_complex_bounds h1 h2
  obtain ⟨s, hs, hs1⟩ := exists_real_eq_and_abs_le_one_of_complex_bounds h3 h4
  obtain ⟨γ, γ0, rfl⟩ : ∃ γ : ℝ, 0 < γ ∧ c = γ := ⟨c.re, by simpa using c0.2.2, Complex.ext (by simp) (by simpa using c0.2.1)⟩
  refine ⟨n0, q0, fun v h1 h2 => ?_⟩
  have hv := mem_slitPlane_of_mul_pow_mem_slitPlane γ0 (by simpa using q0) hr h1 (h2.resolve_right fun h => hn h.2)
  have M := PowersOfMonomialSplitAt.complex γ0 hv hr
  have K0 := InterpretationLaws.complex.alg.ne_zero _ _ (M.coeff n)
  have w : PowerExtension.complex.pow (γ * PowerExtension.complex.pow v r) n * (PowerExtension.complex.pow γ n)⁻¹ = PowerExtension.complex.pow v (s : ℂ) := by
    rw [M.pow, ← hs, mul_comm n]; field_simp
  have T := PowersOfPowerMultiplyAt.complex hv hs1
  have y : PowerExtension.complex.pow (PowerExtension.complex.pow v (s : ℂ)) (s : ℂ)⁻¹ = v := by
    rw [(T _).2, mul_inv_cancel₀ (hs ▸ mul_ne_zero n0 q0)]; exact Complex.cpow_one v
  rw [w, hs, y]
  exact ⟨M.coeff n, (T _).1, M.base _, rfl⟩

theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 ∧ env "q" ≠ 0 ∧ ∀ v, P.powDefined v (env "q") →
      P.powDefined (env "c" * P.pow v (env "q")) (env "n") → P.powDefined (env "c") (env "n") ∧
      P.powDefined (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹ ∧
      P.powDefined (P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹)
        (env "n" * env "q") ∧
      P.pow (P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹)
        (env "n" * env "q") = P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) :
    SubstitutionHoldsForAllExponents I P "x" cs rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution.body rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution.result rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution.integrals rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  have hs := hs env hc
  simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hF hs ⊢
  obtain ⟨n0, q0, hs⟩ := hs
  have hx : ∀ {p v : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id _) h
  have nq0 := mul_ne_zero n0 q0
  have hY : ∀ v, P.powDefined v q → P.powDefined (c * P.pow v q) n →
      HasStrictDerivAt (fun w => P.pow (P.pow (c * P.pow w q) n * (P.pow c n)⁻¹) (n * q)⁻¹) (P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ * v⁻¹) v ∧ P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ ≠ 0 := by
    intro v h1 h2
    obtain ⟨h3, h4, -⟩ := hs v h1 h2
    have u0 := L.pow.ne_zero _ _ h2
    have v0 := L.pow.ne_zero _ _ h1
    refine ⟨(hasStrictDerivAt_powerExtension_comp L.pow ((hasStrictDerivAt_powerExtension_comp L.pow ((hx h1).const_mul c) h2).mul_const (P.pow c n)⁻¹) h4).congr_deriv ?_, L.alg.ne_zero _ _ h4⟩
    have c0 := left_ne_zero_of_mul u0
    have V0 := right_ne_zero_of_mul u0
    have C0 := L.alg.ne_zero _ _ h3
    have X0 := L.alg.ne_zero _ _ h2
    generalize P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ = Y
    generalize P.pow (c * P.pow v q) n = X at X0 ⊢
    generalize P.pow v q = V at V0 ⊢
    generalize P.pow c n = K at C0 ⊢
    field_simp
  have hcst : ∀ᶠ v in 𝓝 t, HasDerivAt (fun w => w * (P.pow (P.pow (c * P.pow w q) n * (P.pow c n)⁻¹) (n * q)⁻¹)⁻¹) 0 v := by
    filter_upwards [hF] with v ⟨⟨h1, h2⟩, _⟩
    obtain ⟨hd, Y0⟩ := hY v h1 h2
    have v0 := L.pow.ne_zero _ _ h1
    refine ((hasDerivAt_id v).mul (hd.hasDerivAt.inv Y0)).congr_deriv ?_
    simp only [id, Pi.inv_apply]
    field_simp
    ring
  refine ⟨t * (P.pow (P.pow (c * P.pow t q) n * (P.pow c n)⁻¹) (n * q)⁻¹)⁻¹, fun v => P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ * v⁻¹, ?_⟩
  filter_upwards [hF, eventually_const_of_hasDerivAt_zero hcst] with v ⟨⟨h1, h2⟩, h4⟩ hC
  obtain ⟨hd, Y0⟩ := hY v h1 h2
  obtain ⟨h3, h5, h6, h7⟩ := hs v h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have C0 := L.alg.ne_zero _ _ h3
  have e1 : b * P.pow c n * (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) = b * P.pow (c * P.pow v q) n := by
    generalize P.pow (c * P.pow v q) n = X
    field_simp
  rw [← hC, h7, e1]
  refine ⟨⟨⟨⟨⟨h1, h2⟩, h3, C0⟩, nq0, .inr h5⟩, hd, mul_ne_zero Y0 (inv_ne_zero v0)⟩, ⟨⟨⟨⟨⟨h1, h2⟩, h3, C0⟩, nq0, .inr h5⟩, Y0⟩, rfl⟩, ⟨⟨h3, .inr h6⟩, h4⟩, ?_⟩
  generalize P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ = Y at Y0 ⊢
  field_simp

theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution_holds_real : rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution.HoldsForAllExponents .real := by
  refine rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution_holds_of_laws InterpretationLaws.real fun env hc => ?_
  simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hn, c0, q0⟩ := hc
  have n0 : n ≠ 0 := fun h => hn ⟨0, by simp [h]⟩
  refine ⟨n0, q0, fun v h1 h2 => ?_⟩
  have u0 := h2.resolve_right fun h => hn h.2
  have w0 : 0 < PowerExtension.real.pow (c * PowerExtension.real.pow v q) n * (PowerExtension.real.pow c n)⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos u0 _) (inv_pos.2 (Real.rpow_pos_of_pos c0 _))
  have T := PowersOfPowerMultiplyAt.real w0 (n * q)⁻¹ (n * q)
  refine ⟨.inl c0, .inl w0, T.1, T.2.trans ?_⟩
  rw [inv_mul_cancel₀ (mul_ne_zero n0 q0)]; exact Real.rpow_one _

/-- Instance: `a=b=c=q=1`, `n=1/2`, at `x=1`. -/
theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionSmallExponents_holds_real : rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionSmallExponents.HoldsForAllExponents .real := by
  refine rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution_holds_of_laws InterpretationLaws.real fun env hc => ?_
  simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionSmallExponents] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hn, c0, q0, -, -, -, -⟩ := hc
  have n0 : n ≠ 0 := fun h => hn ⟨0, by simp [h]⟩
  refine ⟨n0, q0, fun v h1 h2 => ?_⟩
  have u0 := h2.resolve_right fun h => hn h.2
  have w0 : 0 < PowerExtension.real.pow (c * PowerExtension.real.pow v q) n * (PowerExtension.real.pow c n)⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos u0 _) (inv_pos.2 (Real.rpow_pos_of_pos c0 _))
  have T := PowersOfPowerMultiplyAt.real w0 (n * q)⁻¹ (n * q)
  refine ⟨.inl c0, .inl w0, T.1, T.2.trans ?_⟩
  rw [inv_mul_cancel₀ (mul_ne_zero n0 q0)]; exact Real.rpow_one _

theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionSmallExponents.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex fun env hc => ?_
  simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionSmallExponents] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hn, c0, q0, h1, h2, h3, h4⟩ := hc
  have n0 : n ≠ 0 := fun h => hn ⟨0, by simp [h]⟩
  obtain ⟨r, rfl, hr⟩ := exists_real_eq_and_abs_le_one_of_complex_bounds h1 h2
  obtain ⟨s, hs, hs1⟩ := exists_real_eq_and_abs_le_one_of_complex_bounds h3 h4
  obtain ⟨γ, γ0, rfl⟩ : ∃ γ : ℝ, 0 < γ ∧ c = γ := ⟨c.re, by simpa using c0.2.2, Complex.ext (by simp) (by simpa using c0.2.1)⟩
  refine ⟨n0, q0, fun v h1 h2 => ?_⟩
  have hv := mem_slitPlane_of_mul_pow_mem_slitPlane γ0 (by simpa using q0) hr h1 (h2.resolve_right fun h => hn h.2)
  have M := PowersOfMonomialSplitAt.complex γ0 hv hr
  have K0 := InterpretationLaws.complex.alg.ne_zero _ _ (M.coeff n)
  have w : PowerExtension.complex.pow (γ * PowerExtension.complex.pow v r) n * (PowerExtension.complex.pow γ n)⁻¹ = PowerExtension.complex.pow v (s : ℂ) := by
    rw [M.pow, ← hs, mul_comm n]; field_simp
  have T := PowersOfPowerMultiplyAt.complex hv hs1
  have y : PowerExtension.complex.pow (PowerExtension.complex.pow v (s : ℂ)) (s : ℂ)⁻¹ = v := by
    rw [(T _).2, mul_inv_cancel₀ (hs ▸ mul_ne_zero n0 q0)]; exact Complex.cpow_one v
  rw [w, hs, y]
  exact ⟨M.coeff n, (T _).1, M.base _, rfl⟩

theorem rubi01_01_03_01Rule054BinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hD : DenominatorHeadHasItsMeaning I)
    {cs : List Condition} (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (∃ q₀ : ℚ, env "n" = q₀) ∧ ∀ v, P.powDefined v (env "q") →
      P.powDefined (env "c" * P.pow v (env "q")) (env "n") → PowersOfMonomialSplitAt P (env "c") v (env "q") ∧ ∀ k : ℕ, k ≠ 0 → PowersOfPowerMultiplyAt P v (k : 𝕜)⁻¹) :
    SubstitutionHoldsForAllExponents I P "x" cs rubi01_01_03_01Rule054BinomialPowerSubstitution.body rubi01_01_03_01Rule054BinomialPowerSubstitution.result rubi01_01_03_01Rule054BinomialPowerSubstitution.integrals rubi01_01_03_01Rule054BinomialPowerSubstitution.substs := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  have hs := hs env hc
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "n" = q₀ → _ := fun A q₀ hq => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := P) hD (A := A) (m := "n") hq
  simp only [rubi01_01_03_01Rule054BinomialPowerSubstitution]
  read_rule at den ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hs ⊢
  obtain ⟨⟨q₀, hq⟩, hs⟩ := hs
  obtain ⟨d1, d2⟩ := den (fun _ => n) q₀ hq
  have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
  have e1 : (q₀.den : 𝕜) + -1 = ((q₀.den - 1 : ℤ) : 𝕜) := by push_cast; ring
  simp only [d1, d2, one_mul, mul_one, true_and, e1]
  generalize hκ : (q₀.den : 𝕜) = κ at k0 ⊢
  refine ⟨1, fun v => P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹, fun v => rfl, fun t hF => ?_⟩
  have key : ∀ v, P.powDefined v q → P.powDefined (c * P.pow v q) n → PowersOfMonomialSplitAt P c v q ∧ PowersOfPowerMultiplyAt P v κ⁻¹ ∧
      P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹ = P.pow v κ⁻¹ := by
    intro v h1 h2
    obtain ⟨M, T⟩ := hs v h1 h2
    have T := hκ ▸ T q₀.den q₀.den_ne_zero
    refine ⟨M, T, ?_⟩
    rw [M.pow, (T _).2, show q * κ⁻¹ = κ⁻¹ + κ⁻¹ * (q + -1) by ring, (L.alg.add _ _ _ (M.base _) (M.base _)).2]
    have a1 := L.alg.ne_zero _ _ (M.coeff κ⁻¹)
    have a2 := L.alg.ne_zero _ _ (M.base (κ⁻¹ * (q + -1)))
    generalize P.pow c κ⁻¹ = A at a1 ⊢
    generalize P.pow v (κ⁻¹ * (q + -1)) = B at a2 ⊢
    field_simp
  have hN := hF.self_of_nhds
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN
  obtain ⟨M, T, e⟩ := key t h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have Y0 := L.alg.ne_zero _ _ (M.base κ⁻¹)
  have hd : HasStrictDerivAt (fun v => P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹)
      (κ⁻¹ * P.pow t κ⁻¹ * t⁻¹) t := by
    refine ((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id t) (M.base κ⁻¹)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [id]; field_simp
    · filter_upwards [hF] with v hv
      exact (key v hv.1.1 hv.1.2).2.2.symm
  have pk : P.pow (P.pow t κ⁻¹) κ = t := by rw [(T _).2, inv_mul_cancel₀ k0]; exact L.pow.pow_one _
  have pd : P.powDefined (P.pow t κ⁻¹) κ := (T _).1
  have C0 := L.alg.ne_zero _ _ (M.coeff n)
  have e2 : b * P.pow c n * P.pow t (n * q) = b * P.pow (c * P.pow t q) n := by rw [M.pow, mul_comm q n]; ring
  have e3 : κ * P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * (κ⁻¹ * P.pow t κ⁻¹ * t⁻¹) = 1 := by
    have : P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * P.pow t κ⁻¹ = t := by
      rw [L.pow.pow_int, ← zpow_add_one₀ Y0, sub_add_cancel, ← L.pow.pow_int, Int.cast_natCast, hκ, pk]
    calc _ = κ * κ⁻¹ * (P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * P.pow t κ⁻¹) * t⁻¹ := by ring
      _ = 1 := by rw [this, mul_inv_cancel₀ k0, one_mul, mul_inv_cancel₀ v0]
  refine ⟨_, ?_, hd, mul_ne_zero (mul_ne_zero (inv_ne_zero k0) Y0) (inv_ne_zero v0), ?_, ?_, fun z => (one_mul z).symm⟩
  · exact ⟨⟨h1, k0, .inr (M.dom _)⟩, ⟨⟨k0, .inr (M.coeff _)⟩, ⟨k0, .inr (M.base _)⟩, (T _).1⟩, mul_ne_zero (L.alg.ne_zero _ _ (M.coeff _)) (L.alg.ne_zero _ _ (T _).1)⟩
  · dsimp only
    rw [e, pk, e2]
    exact ⟨L.pow.int_defined _ _ Y0, ⟨M.coeff n, pd, .inr (M.base _)⟩, h3⟩
  · dsimp only
    rw [e, pk, e2, one_mul]
    generalize P.pow (a + b * P.pow (c * P.pow t q) n) p = F
    
    linear_combination -(F) * e3

theorem rubi01_01_03_01Rule054BinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule054BinomialPowerSubstitution.heads rubi01_01_03_01Rule054BinomialPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule054BinomialPowerSubstitution.heads, Heads.denominator], fun E hE =>
    rubi01_01_03_01Rule054BinomialPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (hE Heads.denominator (by simp [rubi01_01_03_01Rule054BinomialPowerSubstitution.heads]) _ rfl) fun env hc => ?_⟩
  simp only [rubi01_01_03_01Rule054BinomialPowerSubstitution] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hr, hn, c0, hq⟩ := hc
  refine ⟨hr, fun v h1 h2 => ?_⟩
  have u0 := h2.resolve_right fun h => hn h.2
  have v0 := pos_of_pow_pos_of_not_even_exponent hq h1 ((mul_pos_iff_of_pos_left c0).1 u0)
  exact ⟨.realWithHeads E (.real c0 v0 q), fun k _ => .realWithHeads E (.real v0 _)⟩

theorem rubi01_01_03_01Rule054BinomialPowerSubstitutionSmallExponents_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule054BinomialPowerSubstitutionSmallExponents.heads rubi01_01_03_01Rule054BinomialPowerSubstitutionSmallExponents .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule054BinomialPowerSubstitutionSmallExponents.heads, Heads.denominator], fun E hE =>
    rubi01_01_03_01Rule054BinomialPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (hE Heads.denominator (by simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionSmallExponents.heads]) _ rfl) fun env hc => ?_⟩
  simp only [rubi01_01_03_01Rule054BinomialPowerSubstitutionSmallExponents] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hr, hn, c0, q0, h1, h2⟩ := hc
  obtain ⟨r, rfl, hr1⟩ := exists_real_eq_and_abs_le_one_of_complex_bounds h1 h2
  obtain ⟨γ, γ0, rfl⟩ : ∃ γ : ℝ, 0 < γ ∧ c = γ := ⟨c.re, by simpa using c0.2.2, Complex.ext (by simp) (by simpa using c0.2.1)⟩
  refine ⟨hr, fun v h1 h2 => ?_⟩
  have hv := mem_slitPlane_of_mul_pow_mem_slitPlane γ0 (by simpa using q0) hr1 h1 (h2.resolve_right fun h => hn h.2)
  refine ⟨.complexWithHeads E (.complex γ0 hv hr1), fun k hk => .complexWithHeads E ?_⟩
  have := PowersOfPowerMultiplyAt.complex hv (r := (k : ℝ)⁻¹) (by rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk))
  simpa using this

theorem rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hD : DenominatorHeadHasItsMeaning I)
    {cs : List Condition} (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (∃ q₀ : ℚ, env "n" = q₀) ∧ ∀ v, P.powDefined v (env "q") →
      P.powDefined (env "c" * P.pow v (env "q")) (env "n") → PowersOfMonomialSplitAt P (env "c") v (env "q") ∧ ∀ k : ℕ, k ≠ 0 → PowersOfPowerMultiplyAt P v (k : 𝕜)⁻¹) :
    SubstitutionHoldsForAllExponents I P "x" cs rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution.body rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution.result rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution.integrals rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution.substs := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  have hs := hs env hc
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "n" = q₀ → _ := fun A q₀ hq => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := P) hD (A := A) (m := "n") hq
  simp only [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution]
  read_rule at den ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hs ⊢
  obtain ⟨⟨q₀, hq⟩, hs⟩ := hs
  obtain ⟨d1, d2⟩ := den (fun _ => n) q₀ hq
  have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
  have e1 : (q₀.den : 𝕜) + -1 = ((q₀.den - 1 : ℤ) : 𝕜) := by push_cast; ring
  simp only [d1, d2, one_mul, mul_one, true_and, e1]
  generalize hκ : (q₀.den : 𝕜) = κ at k0 ⊢
  refine ⟨1, fun v => P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹, fun v => rfl, fun t hF => ?_⟩
  have key : ∀ v, P.powDefined v q → P.powDefined (c * P.pow v q) n → PowersOfMonomialSplitAt P c v q ∧ PowersOfPowerMultiplyAt P v κ⁻¹ ∧
      P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹ = P.pow v κ⁻¹ := by
    intro v h1 h2
    obtain ⟨M, T⟩ := hs v h1 h2
    have T := hκ ▸ T q₀.den q₀.den_ne_zero
    refine ⟨M, T, ?_⟩
    rw [M.pow, (T _).2, show q * κ⁻¹ = κ⁻¹ + κ⁻¹ * (q + -1) by ring, (L.alg.add _ _ _ (M.base _) (M.base _)).2]
    have a1 := L.alg.ne_zero _ _ (M.coeff κ⁻¹)
    have a2 := L.alg.ne_zero _ _ (M.base (κ⁻¹ * (q + -1)))
    generalize P.pow c κ⁻¹ = A at a1 ⊢
    generalize P.pow v (κ⁻¹ * (q + -1)) = B at a2 ⊢
    field_simp
  have hN := hF.self_of_nhds
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN
  obtain ⟨M, T, e⟩ := key t h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have Y0 := L.alg.ne_zero _ _ (M.base κ⁻¹)
  have hd : HasStrictDerivAt (fun v => P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹)
      (κ⁻¹ * P.pow t κ⁻¹ * t⁻¹) t := by
    refine ((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id t) (M.base κ⁻¹)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [id]; field_simp
    · filter_upwards [hF] with v hv
      exact (key v hv.1.1 hv.1.2).2.2.symm
  have pk : P.pow (P.pow t κ⁻¹) κ = t := by rw [(T _).2, inv_mul_cancel₀ k0]; exact L.pow.pow_one _
  have pd : P.powDefined (P.pow t κ⁻¹) κ := (T _).1
  have C0 := L.alg.ne_zero _ _ (M.coeff n)
  have e2 : b * P.pow c n * P.pow t (n * q) = b * P.pow (c * P.pow t q) n := by rw [M.pow, mul_comm q n]; ring
  have e3 : κ * P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * (κ⁻¹ * P.pow t κ⁻¹ * t⁻¹) = 1 := by
    have : P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * P.pow t κ⁻¹ = t := by
      rw [L.pow.pow_int, ← zpow_add_one₀ Y0, sub_add_cancel, ← L.pow.pow_int, Int.cast_natCast, hκ, pk]
    calc _ = κ * κ⁻¹ * (P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * P.pow t κ⁻¹) * t⁻¹ := by ring
      _ = 1 := by rw [this, mul_inv_cancel₀ k0, one_mul, mul_inv_cancel₀ v0]
  refine ⟨_, ?_, hd, mul_ne_zero (mul_ne_zero (inv_ne_zero k0) Y0) (inv_ne_zero v0), ?_, ?_, fun z => (one_mul z).symm⟩
  · exact ⟨⟨h1, k0, .inr (M.dom _)⟩, ⟨⟨k0, .inr (M.coeff _)⟩, ⟨k0, .inr (M.base _)⟩, (T _).1⟩, mul_ne_zero (L.alg.ne_zero _ _ (M.coeff _)) (L.alg.ne_zero _ _ (T _).1)⟩
  · dsimp only
    rw [e, pk, e2]
    exact ⟨L.pow.int_defined _ _ Y0, ⟨M.coeff n, pd, .inr (M.base _)⟩, h3⟩
  · dsimp only
    rw [e, pk, e2, one_mul]
    generalize P.pow (a + b * P.pow (c * P.pow t q) n) p = F
    
    linear_combination -(F) * e3

theorem rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution.heads rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution.heads, Heads.denominator], fun E hE =>
    rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (hE Heads.denominator (by simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution.heads]) _ rfl) fun env hc => ?_⟩
  simp only [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hr, hn, c0, hq⟩ := hc
  refine ⟨hr, fun v h1 h2 => ?_⟩
  have u0 := h2.resolve_right fun h => hn h.2
  have v0 := pos_of_pow_pos_of_not_even_exponent hq h1 ((mul_pos_iff_of_pos_left c0).1 u0)
  exact ⟨.realWithHeads E (.real c0 v0 q), fun k _ => .realWithHeads E (.real v0 _)⟩

theorem rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionSmallExponents_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionSmallExponents.heads rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionSmallExponents .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionSmallExponents.heads, Heads.denominator], fun E hE =>
    rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (hE Heads.denominator (by simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionSmallExponents.heads]) _ rfl) fun env hc => ?_⟩
  simp only [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionSmallExponents] at hc
  read_rule at hc
  generalize env "c" = c, env "n" = n, env "q" = q at hc ⊢
  obtain ⟨hr, hn, c0, q0, h1, h2⟩ := hc
  obtain ⟨r, rfl, hr1⟩ := exists_real_eq_and_abs_le_one_of_complex_bounds h1 h2
  obtain ⟨γ, γ0, rfl⟩ : ∃ γ : ℝ, 0 < γ ∧ c = γ := ⟨c.re, by simpa using c0.2.2, Complex.ext (by simp) (by simpa using c0.2.1)⟩
  refine ⟨hr, fun v h1 h2 => ?_⟩
  have hv := mem_slitPlane_of_mul_pow_mem_slitPlane γ0 (by simpa using q0) hr1 h1 (h2.resolve_right fun h => hn h.2)
  refine ⟨.complexWithHeads E (.complex γ0 hv hr1), fun k hk => .complexWithHeads E ?_⟩
  have := PowersOfPowerMultiplyAt.complex hv (r := (k : ℝ)⁻¹) (by rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk))
  simpa using this

theorem rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficient_holds_real : rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficient.HoldsForAllExponents .real := by
  refine rubi01_01_03_01Rule053BinomialPowerSubstitution_holds_of_laws InterpretationLaws.real (cs := rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficient.conditions) fun env hc => ?_
  simp only [rubi01_01_03_01Rule053BinomialPowerSubstitutionPositiveCoefficient, rubi01_01_03_01Rule053BinomialPowerSubstitution] at hc
  read_rule at hc
  have key : ∀ v, PowerExtension.real.powDefined v (env "q") → 0 < env "c" * PowerExtension.real.pow v (env "q") := fun v h => mul_pos hc.2.1 (by
    rcases h with h | ⟨v0, k, hk⟩
    · exact Real.rpow_pos_of_pos h _
    · obtain ⟨j, hj⟩ := hc.2.2.1.resolve_left fun h => h ⟨k, hk⟩
      have e : k = 2 * j := by
        have : (k : ℝ) = 2 * j := by rw [← hj, ← hk]; ring
        exact_mod_cast this
      rw [hk, InterpretationLaws.real.pow.pow_int, e, zpow_mul]
      exact zpow_pos (by positivity) _)
  exact ⟨hc.2.2.2, fun v h _ => .inl (key v h), hc.1⟩

theorem rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficient_holds_real : rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficient.HoldsForAllExponents .real := by
  refine rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution_holds_of_laws InterpretationLaws.real (cs := rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficient.conditions) fun env hc => ?_
  simp only [rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitutionPositiveCoefficient, rubi01_01_03_01Version4_16Rule050BinomialPowerSubstitution] at hc
  read_rule at hc
  have key : ∀ v, PowerExtension.real.powDefined v (env "q") → 0 < env "c" * PowerExtension.real.pow v (env "q") := fun v h => mul_pos hc.2.1 (by
    rcases h with h | ⟨v0, k, hk⟩
    · exact Real.rpow_pos_of_pos h _
    · obtain ⟨j, hj⟩ := hc.2.2.1.resolve_left fun h => h ⟨k, hk⟩
      have e : k = 2 * j := by
        have : (k : ℝ) = 2 * j := by rw [← hj, ← hk]; ring
        exact_mod_cast this
      rw [hk, InterpretationLaws.real.pow.pow_int, e, zpow_mul]
      exact zpow_pos (by positivity) _)
  exact ⟨hc.2.2.2, fun v h _ => .inl (key v h), hc.1⟩

end OSR.Rubi
