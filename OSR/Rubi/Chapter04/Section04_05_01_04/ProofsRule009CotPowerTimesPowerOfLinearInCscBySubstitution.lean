module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRules001To024
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.SubstitutionValues

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem cot_half_power_substitution_identity {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {a b d T W R : 𝕜} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hW : W ≠ 0) (hT : T ≠ 0)
    (hab : a^2 = b^2) (hWT : W^2 = 1 + T^2) (hR : R^2 = a + b*W) (j l : ℤ) :
    let V := a+b*W
    let Y := T*R⁻¹
    let Q := 2+a*Y^2
    let D := 1+a*Y^2
    let dy := (-(1+T^2) * d) * R⁻¹ + T * (-1 * R^(-2:ℤ) * (2⁻¹ * (R*V⁻¹) * (b * (-(W*T)*d))))
    R ≠ 0 → Q ≠ 0 ∧ D ≠ 0 ∧ Y ≠ 0 ∧ dy ≠ 0 ∧
      (-2 * a^(j+l+1) * d⁻¹) * (Y^(2*j) * Q^(j+l) * D⁻¹ * dy) = T^(2*j) * (R*V^l) := by
  intro V Y Q D dy hR0
  change R^2 = V at hR
  have hV : V ≠ 0 := by rw [← hR]; exact pow_ne_zero 2 hR0
  have hTY : a^2 * T^2 = V * (V - 2*a) := by
    dsimp [V]
    linear_combination -a^2*hWT + W^2*hab
  have hY : Y^2 = (V-2*a) * (a^2)⁻¹ := by
    dsimp [Y]
    rw [mul_pow, inv_pow, hR]
    field_simp
    simpa only [mul_comm (T^2)] using hTY
  have hQ : Q = V * a⁻¹ := by dsimp only [Q]; rw [hY]; field_simp; ring
  have hD : D = b * W * a⁻¹ := by dsimp only [D]; rw [hY]; dsimp [V]; field_simp; ring
  have hB : a^2 * W = b * (V - a) := by dsimp [V]; rw [hab]; ring
  have hbr : a^2 * (b*T^2-2*W*V) = -b*V^2 := by linear_combination b*hTY - 2*V*hB
  have hdY : dy = -b*d*W*R*((2*a^2)⁻¹) := by
    dsimp only [dy]
    rw [← hWT]
    simp only [zpow_neg, zpow_ofNat]
    have hinv : R⁻¹ = R*V⁻¹ := by field_simp; exact hR.symm
    rw [hR, hinv]
    generalize V = v at *
    calc
      _ = d*W*R*(b*T^2-2*W*v)/(2*v^2) := by field_simp; ring
      _ = _ := by field_simp; linear_combination hbr
  have hQ0 := mul_ne_zero hV (inv_ne_zero ha)
  have hD0 := mul_ne_zero (mul_ne_zero hb hW) (inv_ne_zero ha)
  refine ⟨by rwa [hQ], by rwa [hD], mul_ne_zero hT (inv_ne_zero hR0), ?_, ?_⟩
  · rw [hdY]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hd) hW) hR0)
      (inv_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha)))
  · have hpow : Y^(2*j : ℤ) = T^(2*j : ℤ) * (V^j)⁻¹ := by
      dsimp only [Y]
      rw [mul_zpow, inv_zpow, zpow_mul R 2 j, zpow_ofNat, hR]
    rw [hpow, hQ, hD, hdY]
    rw [mul_zpow, inv_zpow, zpow_add₀ ha, zpow_one, zpow_add₀ hV]
    field_simp [zpow_ne_zero _ ha, zpow_ne_zero _ hV]

private theorem cot_half_power_substitution_holds {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hRoot : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution.conditions
      rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution.body
      rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution.result
      rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution.integrals
      rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  slope_values [rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨hab, ⟨j, hm⟩, ⟨l, hn⟩, hd, _, ha, hb, _⟩ := hc
  have hab' : a^2 = b^2 := by linear_combination hab
  have hmi : m = ((2*j : ℤ):𝕜) := by push_cast; linear_combination 2*hm
  have hni : n = 2⁻¹ + (l:𝕜) := by linear_combination hn
  have hl₁ : m*2⁻¹ + n + -1*2⁻¹ = ((j+l : ℤ):𝕜) := by push_cast; linear_combination hm + hn
  have hl₂ : m*2⁻¹ + n + 1*2⁻¹ = ((j+l+1 : ℤ):𝕜) := by push_cast; linear_combination hm + hn
  have hnnot : ¬∃ k : ℤ, n = k := by
    rintro ⟨k, hk⟩
    have hh : (((2*(k-l):ℤ):𝕜)) = (1:𝕜) := by push_cast; linear_combination 2*hn - 2*hk
    have h : 2*(k-l) = 1 := by exact_mod_cast hh
    omega
  refine ⟨-2 * a^(j+l+1 : ℤ) * d⁻¹, .of_forall fun x hx => ?_⟩
  change (I.fnDefined .cot (c+d*x) ∧ P.powDefined (I.fn .cot (c+d*x)) m) ∧
    I.fnDefined .csc (c+d*x) ∧ P.powDefined (a + b*I.fn .csc (c+d*x)) n at hx
  let T := I.fn .cot (c+d*x)
  let W := I.fn .csc (c+d*x)
  let V := a+b*W
  let R := I.root V 2
  have hT : T ≠ 0 := L.pow.ne_zero _ _ hx.1.2
  have hV : V ≠ 0 := L.pow.ne_zero _ _ hx.2.2
  have hRoot' := hRoot V n hx.2.2 hnnot
  have hR := L.root_ne_zero hRoot' hV
  have hs := L.fn.csc_ne _ hx.2.1
  have hW : W ≠ 0 := by dsimp [W]; rw [L.fn.csc_eq]; exact inv_ne_zero hs
  have hWT : W^2 = 1 + T^2 := by
    dsimp [W, T]
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -(L.fn.sq (c+d*x))
  have H := cot_half_power_substitution_identity ha hb hd hW hT hab' hWT (L.root_sq V hRoot') j l hR
  have hnv := (L.pow_eq_of_half_integer_exponent l hx.2.2 hni (r := R*V^l) rfl).2
  rw [hmi] at hl₁ hl₂
  simp only [hmi, hl₁, hl₂, L.pow.pow_int, hnv]
  exact ⟨⟨⟨hx.1.1, ⟨hx.2.1, hRoot'⟩, hR⟩, FunctionHasDerivativeAt.cot L.fn hx.1.1 rfl,
      FunctionHasDerivativeAt.csc L.fn hx.2.1 rfl, hV⟩,
    ⟨⟨L.pow.int_defined _ _ H.2.2.1, L.pow.int_defined _ _ H.1⟩, H.2.1⟩,
    ⟨L.pow.int_defined _ _ ha, hd⟩, trivial, H.2.2.2.2, H.2.2.2.1⟩

/-- Instance: `a=b=d=1, c=π/4, m=2, n=1/2, x=0`. -/
theorem rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution_holds_real :
    rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution.HoldsForAllExponents .real :=
  cot_half_power_substitution_holds InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real root_defined_of_pow_defined_of_not_int_real

/-- Instance: `a=b=d=1, c=π/4, m=2, n=1/2, x=0`. -/
theorem rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution_holds_complex :
    rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  cot_half_power_substitution_holds InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex root_defined_of_pow_defined_of_not_int_complex

end OSR.Rubi
