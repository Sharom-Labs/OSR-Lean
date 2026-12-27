module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRules001To016

public import OSR.Rubi.Chapter03.Section03_02_03.ProofsRule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads

/-!
# Reductions with the conditions on the denominators only

Rubi 4.17.3.0 3.2.3 #9 test its parameters to decide when to use the formula.
The variants `DenominatorConditions` keep only what the result divides by and the equations between the coefficients: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0 3.2.3 #9, with the conditions on its denominators only: only `h j - g k = 0` and `k n t (m + 1) ≠ 0` is left. -/
def rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions : CalculusRule := { rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate with
  id := rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 3.2.3 #9, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "h") (.var "j")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "k"))) (.int 0), .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions.conditions
      rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions.body rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions.result
      rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions, rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r, env "s" = s, env "t" = t_ at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨⟨hbd, hbe⟩, hbf⟩, hbg⟩, hbh⟩ := hF
  obtain ⟨he1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbh.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (s + t_ * I.ln (i * P.pow (g + h * x) n)) (m + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg, hbh] with x hba hbb hbc hbd hbe hbf hbg hbh
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero _ _ hbf
    have hbh0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbh
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg, hbh] with x hba hbb hbc hbd hbe hbf hbg hbh
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero _ _ hbf
    have hbh0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbh
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => s + t_ * I.ln (i * P.pow (g + h * v) n))
    hd1.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => i * P.pow (g + h * v) n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => g + h * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _)).fun_mul (hasDerivAt_fun_comp (f := fun v => e * P.pow (f * P.pow (a + b * v) p * P.pow (c + d * v) q) r)
    (lc.ln _ hbg.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => f * P.pow (a + b * v) p * P.pow
    (c + d * v) q) hbf.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => a + b * v)
    hbd.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hbe.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)))).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) (m + 1) = P.pow
    (s + t_ * I.ln (i * P.pow (g + h * t) n)) m * (s + t_ * I.ln (i * P.pow (g + h * t) n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbg hbh hd1 h1 h2 hp1
  generalize I.ln (e * P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r) = ln1 at *
  generalize P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r = W1 at *
  generalize P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) (m + 1) = W2 at *
  generalize P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) m = W3 at *
  generalize I.ln (i * P.pow (g + h * t) n) = ln2 at *
  generalize P.pow (g + h * t) n = W4 at *
  generalize P.pow (a + b * t) p = W5 at *
  generalize P.pow (c + d * t) q = W6 at *
  generalize hz1 : g + h * t = z1 at *
  generalize hz3 : s + t_ * ln2 = z3 at *
  generalize hz4 : a + b * t = z4 at *
  generalize hz5 : c + d * t = z5 at *
  have hbf_f : f ≠ 0 := by
    rintro rfl
    simp at hbf0
  have hbf_W5 : W5 ≠ 0 := by
    rintro rfl
    simp at hbf0
  have hbf_W6 : W6 ≠ 0 := by
    rintro rfl
    simp at hbf0
  generalize hz8 : j + k * t = z8 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3 hz4 hz5 hz8
  grind

theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions_holds_real : rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- Two moving logarithms, with no order selector on their weight. -/
def rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms : CalculusRule :=
  { rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions with
    id := "integration.rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms"
    legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:8"
    offCutComplex := rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy.offCutComplex
    conditions := [.eq (.app2 .add (.app2 .mul (.var "h") (.var "j")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "k"))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

def rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.heads : List HeadSemantics := []

private theorem double_log_chart_contains_divisors {c : Condition}
    (hc : c ∈ rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions.conditions) : c ∈ rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.conditions := by
  simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions, rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms] at hc ⊢
  rcases hc with h | h <;> simp [h]

theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms_holds_complex :
    rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.HoldsForAllExponentsWithHeads rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.heads])
    (fun E _ env hc t hF => by
      change ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.body at hF
      have hthin : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          "x" ([.ne (.var "h") (.int 0), .ne (.var "n") (.int 0), .ne (.var "f") (.int 0)] ++ rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.conditions)
          rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.body rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.offCutComplex := branchCutsAreThin_of_moves (by decide)
      have hbal := hc rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions.conditions[0]
        (double_log_chart_contains_divisors (by simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions]))
      have hdiv := hc rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions.conditions[1]
        (double_log_chart_contains_divisors (by simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions]))
      have heq : env "h" * env "j" - env "g" * env "k" = 0 := by
        simpa [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, sub_eq_add_neg] using hbal
      have hknt : env "k" * env "n" * env "t" * (env "m" + 1) ≠ 0 := by
        simpa [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hdiv
      have hk := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hknt))
      have hn := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hknt))
      let G : Expr := .app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))
      let B : Expr := .app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))
        (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))
      have hG := (definedWithPowers_of_containsSubterm rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.body
        (e := .pow G (.var "n")) (by decide)).1 hF.self_of_nhds
      have hB := (definedWithPowers_of_containsSubterm rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.body
        (e := .pow B (.var "r")) (by decide)).1 hF.self_of_nhds
      have hpG := hG.2.2.resolve_left (by simp [Expr.closed])
      have hpB := hB.2.2.resolve_left (by simp [Expr.closed])
      have hgx : env "g" + env "h" * t ≠ 0 := by
        simpa [G, evalWithPowers] using (PowerDerivativeLaws.complexWithHeads E).ne_zero _ _ hpG
      have hh : env "h" ≠ 0 := by
        intro hz
        have hg : env "g" = 0 := (mul_eq_zero.mp (by simpa [hz] using heq)).resolve_right hk
        simp [hg, hz] at hgx
      have hf : env "f" ≠ 0 := by
        have h := (PowerDerivativeLaws.complexWithHeads E).ne_zero _ _ hpB
        exact fun h0 => by simp [B, evalWithPowers, h0] at h
      exact hthin env (fun c hm => by
        rcases List.mem_append.1 hm with hm | hm
        · simp at hm
          rcases hm with rfl | rfl | rfl <;>
            simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hh, hn, hf]
        · exact hc c hm) t hF)
    fun E _ env hc => rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions_holds_of_laws _ _
      (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) env
      fun c hm => hc c (double_log_chart_contains_divisors hm)


/-- The two arguments vary near `0` and the logarithm weight has negative fractional order. -/
noncomputable def doubleLogSample (s : String) : ℂ :=
  if s = "c" then 2 else if s = "m" then -(1/2) else 1

theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms_instance :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.heads ∧
      (∀ c ∈ rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.conditions, ConditionHoldsWithPrincipalValues
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex doubleLogSample c) ∧
      ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.varyingVariables (Function.update doubleLogSample "x" x) rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms_holds_complex.1
  refine ⟨E, hE, ?_, ?_⟩
  · intro c hc
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms, rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, doubleLogSample]
  · have hA : ∀ᶠ x : ℂ in 𝓝 0, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 0 by fun_prop) (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have hC : ∀ᶠ x : ℂ in 𝓝 0, 2 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 2 + x) 0 by fun_prop) (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have hB : ∀ᶠ x : ℂ in 𝓝 0, (1+x)*(2+x) ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => (1 + x) * (2 + x)) 0 by fun_prop) (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have hU : ∀ᶠ x : ℂ in 𝓝 0, 1 + Complex.log (1 + x) ∈ Complex.slitPlane := by
      have hL := (continuousAt_clog (by simp : 1 + (0 : ℂ) ∈ Complex.slitPlane)).comp
        (f := fun x : ℂ => 1 + x) (by fun_prop)
      exact (show ContinuousAt (fun x : ℂ => 1 + Complex.log (1 + x)) 0 from continuousAt_const.add hL)
        (Complex.isOpen_slitPlane.mem_nhds (by simp))
    filter_upwards [hA, hC, hB, hU] with x ha hc hb hu
    norm_num [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyWithTwoMovingLogarithms, rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerateDenominatorConditions, rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, doubleLogSample, HasValueOffCuts, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers,
      PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PrincipalDomain.complex, Complex.cpow_one, ha, hb, hc, hu, Complex.slitPlane_ne_zero ha,
      Complex.slitPlane_ne_zero hb]

end OSR.Rubi
