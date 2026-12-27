module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-!
# Rubi section 1.1.1.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_04Rule046FourLinearPowersPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_04Rule046FourLinearPowersPowerRewriting.conditions rubi01_01_01_04Rule046FourLinearPowersPowerRewriting.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))),
        (.app2 .mul (.var "m") (.var "r"))), ((.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x"))), (.app2 .mul (.var "n") (.var "r"))),
        ((.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))),
        (.app2 .mul (.var "p") (.var "r"))), ((.app2 .add (.var "g")
        (.app2 .mul (.var "h") (.var "x"))), (.app2 .mul (.var "q") (.var "r")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule046FourLinearPowersPowerRewriting.conditions F' rubi01_01_01_04Rule046FourLinearPowersPowerRewriting.result rubi01_01_01_04Rule046FourLinearPowersPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_04Rule046FourLinearPowersPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "i" = i, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r
      at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have d0 : P.powDefined ((a + (b * x))) (m) := by grind
  have n0 := L.pow.ne_zero _ _ d0
  have y0 := (PowerEquals.self d0).ne_zero L
  have s0 := L.pow_sub_one (p := m) n0
  have d1 : P.powDefined ((c + (d * x))) (n) := by grind
  have n1 := L.pow.ne_zero _ _ d1
  have y1 := (PowerEquals.self d1).ne_zero L
  have s1 := L.pow_sub_one (p := n) n1
  have d2 : P.powDefined ((e + (f * x))) (p) := by grind
  have n2 := L.pow.ne_zero _ _ d2
  have y2 := (PowerEquals.self d2).ne_zero L
  have s2 := L.pow_sub_one (p := p) n2
  have d3 : P.powDefined ((g + (h * x))) (q) := by grind
  have n3 := L.pow.ne_zero _ _ d3
  have y3 := (PowerEquals.self d3).ne_zero L
  have s3 := L.pow_sub_one (p := q) n3
  have d4 : P.powDefined (((((i * P.pow ((a + (b * x))) (m)) * P.pow ((c + (d * x))) (n)) * P.pow
      ((e + (f * x))) (p)) * P.pow ((g + (h * x))) (q))) (r) := by grind
  have n4 := L.pow.ne_zero _ _ d4
  have k4 : i ≠ 0 := fun h => n4 (by rw [h]; simp)
  have y4 := (PowerEquals.self d4).ne_zero L
  have s4 := L.pow_sub_one (p := r) n4
  have d5 : P.powDefined ((a + (b * x))) ((m * r)) := by grind
  have y5 := (PowerEquals.self d5).ne_zero L
  have d6 : P.powDefined ((c + (d * x))) ((n * r)) := by grind
  have y6 := (PowerEquals.self d6).ne_zero L
  have d7 : P.powDefined ((e + (f * x))) ((p * r)) := by grind
  have y7 := (PowerEquals.self d7).ne_zero L
  have d8 : P.powDefined ((g + (h * x))) ((q * r)) := by grind
  have y8 := (PowerEquals.self d8).ne_zero L
  refine ⟨by grind, by grind, ?_, ?_⟩
  · try simp only [s0, s1, s2, s3, s4]
    try generalize P.pow ((g + (h * x))) ((q * r)) = g8 at *
    try generalize P.pow ((e + (f * x))) ((p * r)) = g7 at *
    try generalize P.pow ((c + (d * x))) ((n * r)) = g6 at *
    try generalize P.pow ((a + (b * x))) ((m * r)) = g5 at *
    try generalize P.pow (((((i * P.pow ((a + (b * x))) (m)) * P.pow ((c + (d * x))) (n)) * P.pow
      ((e + (f * x))) (p)) * P.pow ((g + (h * x))) (q))) (r) = g4 at *
    try generalize P.pow ((g + (h * x))) (q) = g3 at *
    try generalize P.pow ((e + (f * x))) (p) = g2 at *
    try generalize P.pow ((c + (d * x))) (n) = g1 at *
    try generalize P.pow ((a + (b * x))) (m) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)
  · try generalize P.pow ((g + (h * x))) ((q * r)) = g8 at *
    try generalize P.pow ((e + (f * x))) ((p * r)) = g7 at *
    try generalize P.pow ((c + (d * x))) ((n * r)) = g6 at *
    try generalize P.pow ((a + (b * x))) ((m * r)) = g5 at *
    try generalize P.pow (((((i * P.pow ((a + (b * x))) (m)) * P.pow ((c + (d * x))) (n)) * P.pow
      ((e + (f * x))) (p)) * P.pow ((g + (h * x))) (q))) (r) = g4 at *
    try generalize P.pow ((g + (h * x))) (q) = g3 at *
    try generalize P.pow ((e + (f * x))) (p) = g2 at *
    try generalize P.pow ((c + (d * x))) (n) = g1 at *
    try generalize P.pow ((a + (b * x))) (m) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_04Rule046FourLinearPowersPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_04Rule046FourLinearPowersPowerRewriting.conditions rubi01_01_01_04Rule046FourLinearPowersPowerRewriting.body rubi01_01_01_04Rule046FourLinearPowersPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_04Rule046FourLinearPowersPowerRewriting] at hc'
  simp only [rubi01_01_01_04Rule046FourLinearPowersPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_04Rule046FourLinearPowersPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v =>
        by
      slope_values [rubi01_01_01_04Rule046FourLinearPowersPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_04Rule046FourLinearPowersPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v =>
        by
      slope_values [rubi01_01_01_04Rule046FourLinearPowersPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_04Rule046FourLinearPowersPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "f")) (by grind)).const_add ((env "e"))).congr fun v =>
        by
      slope_values [rubi01_01_01_04Rule046FourLinearPowersPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_04Rule046FourLinearPowersPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "h")) (by grind)).const_add ((env "g"))).congr fun v =>
        by
      slope_values [rubi01_01_01_04Rule046FourLinearPowersPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_01_04Rule046FourLinearPowersPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule046FourLinearPowersPowerRewriting.heads rubi01_01_01_04Rule046FourLinearPowersPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_04Rule046FourLinearPowersPowerRewriting.heads]) rubi01_01_01_04Rule046FourLinearPowersPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_04Rule046FourLinearPowersPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_04Rule046FourLinearPowersPowerRewriting]))

end OSR.Rubi
