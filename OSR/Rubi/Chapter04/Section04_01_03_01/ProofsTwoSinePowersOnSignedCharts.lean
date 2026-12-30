module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionValues

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Use the half-angle chart whose denominator vanishes only at the zero of the first sine base. -/
def signedSinePowerChart (R : CalculusRule) (σ : ℤ) : CalculusRule :=
  let x := .var "x"
  let u := .app2 .mul (.pow (.int 2) (.int (-1))) (.app2 .add (.var "e") (.app2 .mul (.var "f") x))
  let s := .app2 .mul (.int σ) (.app1 .sin u)
  let c := .app1 .cos u
  let y := .app2 .mul (.app2 .add c s) (.pow (.app2 .add c (.app2 .mul (.int (-1)) s)) (.int (-1)))
  let iq := .pow (.app2 .add (.int 1) (.pow x (.int 2))) (.int (-1))
  let z := .app2 .mul (.int σ) (.app2 .mul (.app2 .add (.pow x (.int 2)) (.int (-1))) iq)
  let B := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") z)) (.var "m"))
      (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") z)) (.var "n")))
      (.app2 .add (.var "A") (.app2 .mul (.var "B") z))
  { R with
    id := R.id ++ if σ = 1 then "OnPositiveSineChart" else "OnNegativeSineChart"
    shape := .antiderivSubst
    offCutComplex := []
    result := .app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.int σ)) (.pow (.var "f") (.int (-1)))) (.var "I1")
    integrals := [("I1", .app2 .mul iq B)]
    substs := [("I1", y)]
    conditions := [.eq (.app2 .add (.var "a") (.app2 .mul (.int σ) (.var "b"))) (.int 0), .ne (.var "f") (.int 0)] }

private theorem signed_sine_half_angle_values {K : Type*} [Field K] [CharZero K]
    (σ s c f : K) (hσ : σ ^ 2 = 1) (hsc : s ^ 2 + c ^ 2 = 1) (hD : c + -(σ * s) ≠ 0) :
    let A := c + σ * s
    let D := c + -(σ * s)
    let y := A * D⁻¹
    let Q := 1 + y ^ 2
    let dy := (-s * (2⁻¹ * f) + σ * (c * (2⁻¹ * f))) * D⁻¹ + A *
      (-1 * D ^ (-2 : ℤ) * (-s * (2⁻¹ * f) + -(σ * (c * (2⁻¹ * f)))))
    Q ≠ 0 ∧ σ * ((y ^ 2 + -1) * Q⁻¹) = 2 * s * c ∧ dy = (2⁻¹ * (σ * f)) * Q := by
  intro A D y Q dy
  change D ≠ 0 at hD
  have hAD : A ^ 2 + D ^ 2 = 2 := by dsimp [A, D]; linear_combination 2 * hsc + 2 * s ^ 2 * hσ
  have hQ : Q = 2 * (D ^ 2)⁻¹ := by
    dsimp [Q, y]
    field_simp [hD]
    linear_combination hAD
  have hQ0 : Q ≠ 0 := by rw [hQ]; exact mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero 2 hD))
  refine ⟨hQ0, ?_, ?_⟩
  · rw [hQ]
    dsimp only [y]
    field_simp [hD]
    dsimp [A, D]
    linear_combination 4 * s * c * hσ
  · dsimp only [dy]
    rw [hQ]
    simp only [zpow_neg, zpow_ofNat]
    field_simp [hD]
    dsimp [A, D]
    linear_combination 2 * σ * f * hsc

private theorem signed_sine_powers_half_angle_holds {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (k : ℤ) (hk : (k : 𝕜) ^ 2 = 1) :
    let r := signedSinePowerChart rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm k
    SubstitutionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals r.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by rfl) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  slope_values [signedSinePowerChart] at hc ht ⊢
  slope_values [rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "m" = m at *
  let σ : 𝕜 := k
  have hσ : σ ^ 2 = 1 := hk
  have hσ0 : σ ≠ 0 := by intro h; simp [h] at hσ
  obtain ⟨hbal, hf⟩ := hc
  refine ⟨2 * σ * f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e + f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hD : I.cos u + -(σ * I.sin u) ≠ 0 := by
    intro h
    have hcos : I.cos u = σ * I.sin u := by linear_combination h
    have hsin' : I.sin (e+f*x) = σ := by
      rw [hsin, hcos]
      have htr := L.fn.sq u
      rw [hcos] at htr
      linear_combination σ * htr - σ * I.sin u ^ 2 * hσ
    exact (L.pow.ne_zero _ _ hx.1) (hsin' ▸ (show a + b * σ = 0 by linear_combination hbal))
  obtain ⟨hQ, hZ, hDy⟩ := signed_sine_half_angle_values σ (I.sin u) (I.cos u) f hσ (L.fn.sq u) hD
  have hDy0 : (2⁻¹ * (σ * f)) * (1 + ((I.cos u + σ * I.sin u) * (I.cos u + -(σ * I.sin u))⁻¹)^2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero two_ne_zero) (mul_ne_zero hσ0 hf)) hQ
  dsimp [u, σ] at hD hQ hZ hDy hDy0 hsin ⊢
  simp only [neg_one_mul] at hDy
  simp only [neg_one_mul, hZ, ← hsin, one_mul]
  refine ⟨hD, ⟨hQ, ⟨⟨hQ, hx.1⟩, hQ, hx.2⟩, hQ⟩, hf, trivial, ?_, ?_⟩
  · rw [hDy]
    generalize 1 + ((I.cos u + σ * I.sin u) * (I.cos u + -(σ * I.sin u))⁻¹)^2 = q at hQ ⊢
    field_simp
    simp only [hk, one_mul]
  · rw [hDy]
    exact hDy0

/-- The signed half-angle chart uses the first sine base to stay away from its pole. -/
def rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormOnPositiveSineChart : CalculusRule :=
  signedSinePowerChart rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm 1

theorem rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormOnPositiveSineChart_holds_real :
    rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormOnPositiveSineChart.HoldsForAllExponents .real :=
  signed_sine_powers_half_angle_holds InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real 1 (by norm_num)

theorem rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormOnPositiveSineChart_holds_complex :
    rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormOnPositiveSineChart.HoldsForAllExponents .complex :=  .of_off_all_cuts (by decide) <|
  signed_sine_powers_half_angle_holds InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex 1 (by norm_num)

/-- The signed half-angle chart uses the first sine base to stay away from its pole. -/
def rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormOnNegativeSineChart : CalculusRule :=
  signedSinePowerChart rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm (-1)

theorem rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormOnNegativeSineChart_holds_real :
    rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormOnNegativeSineChart.HoldsForAllExponents .real :=
  signed_sine_powers_half_angle_holds InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real (-1) (by norm_num)

theorem rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormOnNegativeSineChart_holds_complex :
    rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedFormOnNegativeSineChart.HoldsForAllExponents .complex :=  .of_off_all_cuts (by decide) <|
  signed_sine_powers_half_angle_holds InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex (-1) (by norm_num)

/-- The printed squared-coefficient test selects at least one signed chart. -/
theorem signed_sine_charts_cover {K : Type*} [Field K] {a b : K} (h : a ^ 2 = b ^ 2) :
    a + b = 0 ∨ a - b = 0 := by
  exact mul_eq_zero.mp (show (a + b) * (a - b) = 0 by linear_combination h)

end OSR.Rubi
