module

public import OSR.Rubi.Chapter06.Section06_07_07.ProofsSechWithStationaryFactors
import OSR.Toolkit.InverseSecantSubstitution

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A fixed weight can be retained as written, including negative real bases with a defined fixed exponent. -/
def rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitutionWithConstantWeight : CalculusRule :=
  { rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted with
    id := "integration.rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitutionWithConstantWeight"
    shape := .antiderivSubst
    conditions := [.int (.var "n"), .ne (.var "e") (.int 0),
      .or (.eq (.var "b") (.int 0)) (.eq (.var "c") (.int 0))]
    result := .app2 .mul
      (.app2 .div (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.var "a"))) (.pow (.int 2) (.var "n"))) (.var "e")) (.var "I1")
    substs := [("I1", .app1 .exp (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
    integrals := [("I1", .app2 .mul (.pow (.var "x") (.app2 .sub (.var "n") (.int 1)))
      (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.var "n"))))] }

/-- The exponential coordinate leaves a rational residual and uses no logarithm of the weight base. -/
theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitutionWithConstantWeight_holds_real :
    rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitutionWithConstantWeight.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  apply L.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real
  intro env hc
  simp only [rubi06_07_07Rule021ExpTimesSechPowerClosedFormByRationalSubstitutionWithConstantWeight,
    rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨⟨n, hn⟩, he, hb⟩ := hc
  let u (v : ℝ) := env "d" + env "e" * v
  let y (v : ℝ) := Real.exp (u v)
  let W := (env "F") ^ (env "c" * env "a")
  let C := W * (2 : ℝ) ^ env "n" / env "e"
  refine ⟨y, fun v => y v * env "e", fun _ => C, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro t ht _
  have hconst : env "c" * (env "a" + env "b" * t) = env "c" * env "a" := by
    rcases hb with hb | hc <;> simp [*]
  have hW : PowerExtension.real.powDefined (env "F") (env "c" * env "a") := by
    rw [← hconst]
    simpa using ht.1
  have hu : HasDerivAt u (env "e") t := by
    simpa [u] using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have hy : HasDerivAt y (y t * env "e") t := (Real.hasDerivAt_exp _).comp t hu
  have y0 : y t ≠ 0 := (Real.exp_pos _).ne'
  have q0 : 1 + y t ^ 2 ≠ 0 := (by positivity : 0 < 1 + y t ^ 2).ne'
  have hsech : FieldInterpretation.real.fn .sech (u t) = 2 * y t * (1 + y t ^ 2)⁻¹ := by
    rw [L.fn.sech_eq, L.fn.cosh_exp]
    change (((y t + (y t)⁻¹) * 2⁻¹)⁻¹) = _
    field_simp
    <;> ring
  have hs : env "n" - 1 = ((n - 1 : ℤ) : ℝ) := by rw [hn, Int.cast_sub, Int.cast_one]
  have hn' : -1 * env "n" = ((-n : ℤ) : ℝ) := by rw [hn, Int.cast_neg, neg_one_mul]
  have hp : PowerExtension.real.powDefined (1 + y t ^ 2) (-1 * env "n") := by
    rw [hn']; exact L.pow.int_defined _ _ q0
  have hz : PowerExtension.real.powDefined (y t) (env "n" - 1) := by
    rw [hs]; exact L.pow.int_defined _ _ y0
  refine ⟨hy, mul_ne_zero y0 he, hasDerivAt_const _ _, ⟨.inr ⟨y0, n - 1, hs⟩, ?_⟩, ?_, ?_⟩
  · exact .inr hp
  · change _ * PowerExtension.real.pow (FieldInterpretation.real.fn .sech (u t)) _ = C * (_ * (y t * env "e"))
    rw [hconst, hs, hn', hn, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, hsech,
      mul_zpow, mul_zpow, inv_zpow, ← zpow_neg]
    have heq : y t ^ (n - 1) * y t = y t ^ n := by rw [← zpow_add_one₀ y0, sub_add_cancel]
    dsimp [C, W]
    rw [hn, Real.rpow_intCast, ← heq]
    field_simp
    rfl
  · rw [hn]
    exact ⟨⟨.inr hW, .inr ⟨two_ne_zero, n, rfl⟩⟩, he⟩

end OSR.Rubi
