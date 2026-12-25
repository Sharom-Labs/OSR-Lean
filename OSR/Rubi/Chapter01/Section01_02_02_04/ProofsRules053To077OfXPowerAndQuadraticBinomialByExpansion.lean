module

public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To109AndUnreleasedRules090To091AndVersion4_16Rules007To066
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsUnreleasedRules090To091AndVersion4_16Rules055To066ByExpansion
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.General
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #51: rewriting as another integral. -/
theorem rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting.conditions
      rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting.body rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting.result
      rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, hi1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting_holds_real : rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting_holds_complex : rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #52: rewriting as another integral. -/
theorem rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting.conditions
      rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting.body rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting.result
      rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, hi1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp

theorem rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting_holds_real : rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting_holds_complex : rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1224c77` with the condition `d ≠ 0`. -/
def rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.int (-2)) (.var "m")] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #77: splitting into two integrals. -/
theorem rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, ho1, hl1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord2.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq_add_int (4) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬(f) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 4) = P.pow (f * t) m * (f * t) ^ 4 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 4) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

end

section
open OSR OSR.Calculus

/-- `rubi1224r49` with the condition `c d^2 + a e^2 - b d e ≠ 0`. -/
def rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "q"),
    .gt (.int (-1)) (.var "q")] ++ [.ne (.app2 .add (.app2 .add
      (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul
      (.app2 .mul (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e")
      (.int 2)))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #49: splitting into two integrals. -/
theorem rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, hl1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_02_02_04Rule055XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1224r50` with the condition `c d^2 + a e^2 ≠ 0`. -/
def rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion with
    id := rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.nint (.var "q"),
    .gt (.int (-1)) (.var "q")] ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #50: splitting into two integrals. -/
theorem rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_02_02_04Rule056XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1224c54` with the condition `c d^2 + a e^2 ≠ 0`. -/
def rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion with
    id := rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.nint (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "m") (.int 1),
    .ge (.int 3) (.var "m")] ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #54: splitting into two integrals. -/
theorem rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, hl1, hl2, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl [(.ne (.pow (.var "d") (.int 2)) (.int 0)), (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0))]
    (by simp [rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl [(.ne (.pow (.var "d") (.int 2)) (.int 0)), (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0))]
    (by simp [rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_04Rule077XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 1.2.2.4 #53, with c d^2 - b d e + a e^2 ≠ 0. -/
def rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")) (.pow (.var "f") (.int 2))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "m") (.int 1),
    .ge (.int 3) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202461
  description := "Rubi 4.17.3.0 1.2.2.4 #53"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#53"

theorem rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.body rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.result rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨H1, -, -, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f
      * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, H10⟩, ⟨hp1.1, hp2.1⟩, H11⟩, ⟨H8, H8⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination f * h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : a + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.2.4 #88, with b^2 - 4 a c ≥ 0. -/
def rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:88"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202467
  description := "RUBI 1.2.2.4 #88"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:88" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#88"

theorem rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.body rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.result rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, Hg1⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H9)) (H12)
  have hn2 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn3 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn5 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨⟨⟨H10, H11⟩, (L.rootDefined_of_nonneg _ Hg1), hn3⟩, ⟨H10, H11⟩, (L.rootDefined_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.rootDefined_of_nonneg _ Hg1), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩,
      (L.rootDefined_of_nonneg _ Hg1), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * x ^ 2 = D1 at *
  generalize eD2 : b + X3 + 2 * c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.2.4 #89, with -a c ≥ 0. -/
def rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:89"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "c"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0)]
  priority := 202468
  description := "RUBI 1.2.2.4 #89"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:89" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#89"

theorem rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.body rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.result rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, Hg1⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn1 : c * (a + c * x ^ 4) ≠ 0 := by
    rw [show c * (a + c * x ^ 4) = c * (a + c * x ^ 4) by ring]
    exact mul_ne_zero (H7) (H10)
  have hn2 : c * x ^ 2 - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn3 : I.root (-1 * a * c) 2 + -1 * c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : c * x ^ 2 + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn5 : I.root (-1 * a * c) 2 + c * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H7))))
  refine ⟨⟨⟨⟨H8, H9⟩, (L.rootDefined_of_nonneg _ Hg1), hn3⟩, ⟨H8, H9⟩, (L.rootDefined_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.rootDefined_of_nonneg _ Hg1), hn6⟩, (L.rootDefined_of_nonneg _ Hg1), hn6⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H7)))
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize I.root (-1 * a * c) 2 = X3 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X3 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X3 + -1 * c * x ^ 2 = D1 at *
  generalize eD2 : X3 + c * x ^ 2 = D2 at *
  generalize eD3 : X3 ^ 2 / -c + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- Rubi 4.17.3.0 1.2.2.4 #63, with c d^2 - b d e + a e^2 ≠ 0. -/
def rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "a", "b", "c", "p", "d", "e"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202471
  description := "Rubi 4.17.3.0 1.2.2.4 #63"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#63"

theorem rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨H1, ⟨k1, hi1⟩, Hg1, ⟨k2, hi2⟩, Hg2, H2, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = 2 * (k2 : 𝕜) := by linear_combination 2 * hi2
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hz1 : x ^ (2 * k2) = (x ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k2 : 𝕜)) (r := (x ^ k2) ^ 2) (2
      * k2) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz1)
  have hr1 := L.root_of_half _ _ k1 H11 (by ring)
  have hz2 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz2
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H11
      (by push_cast; ring) (by rw [hb1])
  have hz3 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H8 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -1 * d * e⁻¹) (e := 2 * (k2 : 𝕜) * 2⁻¹) (r := (-1 : 𝕜) ^ k2
      * d ^ k2 * (e ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (inv_ne_zero (H8)))
      (by ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * k2 = -k2 by ring, hz3])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H9 (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1) k1 (H9)
      (by ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, ])
  have hz4 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H8 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H8)
      (by push_cast; ring) (hz4)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a + b * x ^ 2 + c * x ^ 4) ^ k1) k1 ((L.pow.ne_zero _ _ H11))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H11))) (H12)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H11))⟩, ⟨⟨⟨hp5.1, hp1.1⟩, hp6.1⟩,
      ⟨H8, hp3.1⟩, hp4.1⟩, H12⟩, ⟨⟨⟨⟨H8, hp3.1⟩, hp4.1⟩, hp5.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H8))⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1 H8))⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H8)
  have hx2 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H8)
  have hx3 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H11))
  have hx4 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hs1 := L.root_sq _ hr1
  generalize x ^ k2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize e ^ k2 = X6 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X7 at *
  generalize e ^ k1 = X8 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- Rubi 4.17.3.0 1.2.2.4 #64, with c d^2 + a e^2 ≠ 0. -/
def rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "a", "c", "p", "d", "e"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202472
  description := "Rubi 4.17.3.0 1.2.2.4 #64"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#64"

theorem rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, hi1⟩, Hg1, ⟨k2, hi2⟩, Hg2, H1, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = 2 * (k2 : 𝕜) := by linear_combination 2 * hi2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : x ^ (2 * k2) = (x ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k2 : 𝕜)) (r := (x ^ k2) ^ 2) (2
      * k2) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hr1 := L.root_of_half _ _ k1 H10 (by ring)
  have hz2 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz2
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hz3 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H7 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -1 * d * e⁻¹) (e := 2 * (k2 : 𝕜) * 2⁻¹) (r := (-1 : 𝕜) ^ k2
      * d ^ k2 * (e ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (inv_ne_zero (H7)))
      (by ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * k2 = -k2 by ring, hz3])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H8 (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a
      * e ^ 2 + c * d ^ 2) ^ k1) k1 (H8)
      (by ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, ])
  have hz4 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H7 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H7)
      (by push_cast; ring) (hz4)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a + c
      * x ^ 4) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))) (H11)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))⟩, ⟨⟨⟨hp5.1, hp1.1⟩, hp6.1⟩,
      ⟨H7, hp3.1⟩, hp4.1⟩, H11⟩, ⟨⟨⟨⟨H7, hp3.1⟩, hp4.1⟩, hp5.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H7))⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1 H7))⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
  have hx2 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H7)
  have hx3 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
  have hx4 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hs1 := L.root_sq _ hr1
  generalize x ^ k2 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize e ^ k2 = X6 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X7 at *
  generalize e ^ k1 = X8 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- Rubi 4.17.3.0 1.2.2.4 #67, with c d^2 - b d e + a e^2 ≠ 0. -/
def rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "a", "b", "c", "p", "d", "e"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202475
  description := "Rubi 4.17.3.0 1.2.2.4 #67"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#67"

theorem rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨H1, ⟨k1, hi1⟩, Hg1, ⟨k2, hi2⟩, -, H2, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = 2 * (k2 : 𝕜) := by linear_combination 2 * hi2
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hz1 : x ^ (2 * k2) = (x ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k2 : 𝕜)) (r := (x ^ k2) ^ 2) (2
      * k2) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz1)
  have hr1 := L.root_of_half _ _ k1 H11 (by ring)
  have hz2 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz2
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H11
      (by push_cast; ring) (by rw [hb1])
  have hz3 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H8 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -1 * d * e⁻¹) (e := 2 * (k2 : 𝕜) * 2⁻¹) (r := (-1 : 𝕜) ^ k2
      * d ^ k2 * (e ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (inv_ne_zero (H8)))
      (by ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * k2 = -k2 by ring, hz3])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H9 (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1) k1 (H9)
      (by ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, ])
  have hz4 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H8 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H8)
      (by push_cast; ring) (hz4)
  have hz5 : (-1 : 𝕜) ^ (-k2) = ((-1 : 𝕜) ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz6 : d ^ (-k2) = (d ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H7 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := -1 * d * e⁻¹) (e := -1 * (2 * (k2 : 𝕜))
      * 2⁻¹) (r := ((-1 : 𝕜) ^ k2)⁻¹ * (d ^ k2)⁻¹
      * e ^ k2) (-k2) (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (inv_ne_zero (H8)))
      (by push_cast; ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * (-k2) = k2 by ring, hz5, hz6])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a + b * x ^ 2 + c * x ^ 4) ^ k1) k1 ((L.pow.ne_zero _ _ H11))
      (by ring) (rfl)
  have hz7 : x ^ (-(2 * k2)) = ((x ^ k2) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H10) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (2 * (k2 : 𝕜))) (r := ((x ^ k2) ^ 2)⁻¹) (-(2
      * k2)) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz7)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H11))) (H12)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hp1.1, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H11))⟩, ⟨⟨⟨hp5.1, H8, hp6.1⟩,
      hp7.1⟩, hp4.1, hp8.1⟩, H12⟩, ⟨⟨⟨⟨H8, hp3.1⟩, hp4.1⟩, hp5.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H8))⟩, ⟨H8, hp3.1⟩, hp5.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H8))⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx2 : d ^ k2 ≠ 0 := (zpow_ne_zero k2 H7)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H8)
  have hx4 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H8)
  have hx5 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H10))
  have hx6 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H11))
  have hx7 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hs1 := L.root_sq _ hr1
  generalize x ^ k2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize e ^ k2 = X6 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X7 at *
  generalize e ^ k1 = X8 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- Rubi 4.17.3.0 1.2.2.4 #68, with c d^2 + a e^2 ≠ 0. -/
def rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "a", "c", "p", "d", "e"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202476
  description := "Rubi 4.17.3.0 1.2.2.4 #68"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#68"

theorem rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, hi1⟩, Hg1, ⟨k2, hi2⟩, -, H1, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = 2 * (k2 : 𝕜) := by linear_combination 2 * hi2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : x ^ (2 * k2) = (x ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k2 : 𝕜)) (r := (x ^ k2) ^ 2) (2
      * k2) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hr1 := L.root_of_half _ _ k1 H10 (by ring)
  have hz2 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz2
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hz3 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H7 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -1 * d * e⁻¹) (e := 2 * (k2 : 𝕜) * 2⁻¹) (r := (-1 : 𝕜) ^ k2
      * d ^ k2 * (e ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (inv_ne_zero (H7)))
      (by ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * k2 = -k2 by ring, hz3])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H8 (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a
      * e ^ 2 + c * d ^ 2) ^ k1) k1 (H8)
      (by ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, ])
  have hz4 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H7 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H7)
      (by push_cast; ring) (hz4)
  have hz5 : (-1 : 𝕜) ^ (-k2) = ((-1 : 𝕜) ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz6 : d ^ (-k2) = (d ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H6 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := -1 * d * e⁻¹) (e := -1 * (2 * (k2 : 𝕜))
      * 2⁻¹) (r := ((-1 : 𝕜) ^ k2)⁻¹ * (d ^ k2)⁻¹
      * e ^ k2) (-k2) (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (inv_ne_zero (H7)))
      (by push_cast; ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * (-k2) = k2 by ring, hz5, hz6])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a + c
      * x ^ 4) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  have hz7 : x ^ (-(2 * k2)) = ((x ^ k2) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H9) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (2 * (k2 : 𝕜))) (r := ((x ^ k2) ^ 2)⁻¹) (-(2
      * k2)) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz7)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))) (H11)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hp1.1, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))⟩, ⟨⟨⟨hp5.1, H7, hp6.1⟩,
      hp7.1⟩, hp4.1, hp8.1⟩, H11⟩, ⟨⟨⟨⟨H7, hp3.1⟩, hp4.1⟩, hp5.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H7))⟩, ⟨H7, hp3.1⟩, hp5.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H7))⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx2 : d ^ k2 ≠ 0 := (zpow_ne_zero k2 H6)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
  have hx4 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H7)
  have hx5 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H9))
  have hx6 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
  have hx7 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hs1 := L.root_sq _ hr1
  generalize x ^ k2 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize e ^ k2 = X6 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X7 at *
  generalize e ^ k1 = X8 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- Rubi 4.17.3.0 1.2.2.4 #71, with c d^2 - b d e + a e^2 ≠ 0. -/
def rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:71"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")) (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .add (.app2 .mul (.int (-2)) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "a", "b", "c", "p", "d", "e"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202479
  description := "Rubi 4.17.3.0 1.2.2.4 #71"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#71"

theorem rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨H1, ⟨k1, hi1⟩, -, ⟨k2, hi2⟩, Hg1, H2, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = 2 * (k2 : 𝕜) := by linear_combination 2 * hi2
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hz1 : x ^ (2 * k2) = (x ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k2 : 𝕜)) (r := (x ^ k2) ^ 2) (2
      * k2) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz1)
  have hr1 := L.root_of_half _ _ k1 H11 (by ring)
  have hz2 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz2
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H11
      (by push_cast; ring) (by rw [hb1])
  have hz3 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H8 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -1 * d * e⁻¹) (e := 2 * (k2 : 𝕜) * 2⁻¹) (r := (-1 : 𝕜) ^ k2
      * d ^ k2 * (e ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (inv_ne_zero (H8)))
      (by ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * k2 = -k2 by ring, hz3])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H9 (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1) k1 (H9)
      (by ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, ])
  have hz4 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H8 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H8)
      (by push_cast; ring) (hz4)
  have hz5 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ (-k1) = ((a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := -1
      * ((k1 : 𝕜) - 1 / 2) + -1 * 1 * 2⁻¹) (r := ((a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1)⁻¹) (-k1) (H9)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, hz5])
  have hz6 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H8 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e) (e := -2 * ((k1 : 𝕜) - 1 / 2) + -1
      * 1) (r := ((e ^ k1) ^ 2)⁻¹) (-(2 * k1)) (H8)
      (by push_cast; ring) (hz6)
  have hz7 : (a + b * x ^ 2 + c * x ^ 4) ^ (-k1) = ((a + b * x ^ 2 + c
      * x ^ 4) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a + b * x ^ 2 + c * x ^ 4) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz7)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H11))) (H12)
  refine ⟨⟨⟨hr1, hn2⟩, hp2.1, ⟨⟨hp6.1, hp1.1⟩, ⟨hp7.1, H8, hp3.1⟩, hp8.1⟩, H12⟩, ⟨⟨⟨⟨H8, hp3.1⟩,
      hp4.1⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1 H8))⟩, hp4.1⟩, ?_⟩
  have hx1 : (a + b * x ^ 2 + c * x ^ 4) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx2 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H8)
  have hx4 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H8)
  have hx5 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H11))
  have hx6 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hs1 := L.root_sq _ hr1
  generalize x ^ k2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize e ^ k2 = X6 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X7 at *
  generalize e ^ k1 = X8 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- Rubi 4.17.3.0 1.2.2.4 #72, with c d^2 + a e^2 ≠ 0. -/
def rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:72"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")) (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .add (.app2 .mul (.int (-2)) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "a", "c", "p", "d", "e"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202480
  description := "Rubi 4.17.3.0 1.2.2.4 #72"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#72"

theorem rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, hi1⟩, -, ⟨k2, hi2⟩, Hg1, H1, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = 2 * (k2 : 𝕜) := by linear_combination 2 * hi2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : x ^ (2 * k2) = (x ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k2 : 𝕜)) (r := (x ^ k2) ^ 2) (2
      * k2) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hr1 := L.root_of_half _ _ k1 H10 (by ring)
  have hz2 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz2
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hz3 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H7 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -1 * d * e⁻¹) (e := 2 * (k2 : 𝕜) * 2⁻¹) (r := (-1 : 𝕜) ^ k2
      * d ^ k2 * (e ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (inv_ne_zero (H7)))
      (by ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * k2 = -k2 by ring, hz3])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H8 (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a
      * e ^ 2 + c * d ^ 2) ^ k1) k1 (H8)
      (by ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, ])
  have hz4 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H7 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H7)
      (by push_cast; ring) (hz4)
  have hz5 : (a * e ^ 2 + c * d ^ 2) ^ (-k1) = ((a * e ^ 2 + c
      * d ^ 2) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a * e ^ 2 + c * d ^ 2) ^ k1)⁻¹) (-k1) (H8)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, hz5])
  have hz6 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H7 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e) (e := -2 * ((k1 : 𝕜) - 1 / 2) + -1
      * 1) (r := ((e ^ k1) ^ 2)⁻¹) (-(2 * k1)) (H7)
      (by push_cast; ring) (hz6)
  have hz7 : (a + c * x ^ 4) ^ (-k1) = ((a + c
      * x ^ 4) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a + c * x ^ 4) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz7)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))) (H11)
  refine ⟨⟨⟨hr1, hn2⟩, hp2.1, ⟨⟨hp6.1, hp1.1⟩, ⟨hp7.1, H7, hp3.1⟩, hp8.1⟩, H11⟩, ⟨⟨⟨⟨H7, hp3.1⟩,
      hp4.1⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1 H7))⟩, hp4.1⟩, ?_⟩
  have hx1 : (a + c * x ^ 4) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx2 : (a * e ^ 2 + c * d ^ 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
  have hx4 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H7)
  have hx5 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
  have hx6 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hs1 := L.root_sq _ hr1
  generalize x ^ k2 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize e ^ k2 = X6 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X7 at *
  generalize e ^ k1 = X8 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- Rubi 4.17.3.0 1.2.2.4 #75, with c d^2 - b d e + a e^2 ≠ 0. -/
def rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:75"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .add (.app2 .mul (.int (-2)) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "a", "b", "c", "p", "d", "e"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202483
  description := "Rubi 4.17.3.0 1.2.2.4 #75"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#75"

theorem rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨H1, ⟨k1, hi1⟩, -, ⟨k2, hi2⟩, -, H2, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = 2 * (k2 : 𝕜) := by linear_combination 2 * hi2
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hz1 : x ^ (2 * k2) = (x ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k2 : 𝕜)) (r := (x ^ k2) ^ 2) (2
      * k2) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz1)
  have hr1 := L.root_of_half _ _ k1 H11 (by ring)
  have hz2 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz2
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H11
      (by push_cast; ring) (by rw [hb1])
  have hz3 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H8 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -1 * d * e⁻¹) (e := 2 * (k2 : 𝕜) * 2⁻¹) (r := (-1 : 𝕜) ^ k2
      * d ^ k2 * (e ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (inv_ne_zero (H8)))
      (by ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * k2 = -k2 by ring, hz3])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H9 (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1) k1 (H9)
      (by ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, ])
  have hz4 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H8 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H8)
      (by push_cast; ring) (hz4)
  have hz5 : (-1 : 𝕜) ^ (-k2) = ((-1 : 𝕜) ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz6 : d ^ (-k2) = (d ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H7 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := -1 * d * e⁻¹) (e := -1 * (2 * (k2 : 𝕜))
      * 2⁻¹) (r := ((-1 : 𝕜) ^ k2)⁻¹ * (d ^ k2)⁻¹
      * e ^ k2) (-k2) (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (inv_ne_zero (H8)))
      (by push_cast; ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * (-k2) = k2 by ring, hz5, hz6])
  have hz7 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ (-k1) = ((a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := -1
      * ((k1 : 𝕜) - 1 / 2) + -1 * 1 * 2⁻¹) (r := ((a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1)⁻¹) (-k1) (H9)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, hz7])
  have hz8 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H8 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := e) (e := -2 * ((k1 : 𝕜) - 1 / 2) + -1
      * 1) (r := ((e ^ k1) ^ 2)⁻¹) (-(2 * k1)) (H8)
      (by push_cast; ring) (hz8)
  have hz9 : x ^ (-(2 * k2)) = ((x ^ k2) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H10) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (2 * (k2 : 𝕜))) (r := ((x ^ k2) ^ 2)⁻¹) (-(2
      * k2)) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz9)
  have hz10 : (a + b * x ^ 2 + c * x ^ 4) ^ (-k1) = ((a + b * x ^ 2 + c
      * x ^ 4) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a + b * x ^ 2 + c * x ^ 4) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz10)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H11))) (H12)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hp1.1, hp2.1⟩, ⟨⟨⟨H8, hp6.1⟩, hp7.1⟩, ⟨hp8.1, hp9.1⟩, hp10.1⟩, H12⟩,
      ⟨⟨⟨⟨H8, hp3.1⟩, hp4.1⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1 H8))⟩, ⟨H8, hp3.1⟩, hp4.1⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx2 : (a + b * x ^ 2 + c * x ^ 4) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : d ^ k2 ≠ 0 := (zpow_ne_zero k2 H7)
  have hx5 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H8)
  have hx6 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H8)
  have hx7 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H10))
  have hx8 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H11))
  have hx9 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hs1 := L.root_sq _ hr1
  generalize x ^ k2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize e ^ k2 = X6 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X7 at *
  generalize e ^ k1 = X8 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- Rubi 4.17.3.0 1.2.2.4 #76, with c d^2 + a e^2 ≠ 0. -/
def rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:76"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .add (.app2 .mul (.int (-2)) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "a", "c", "p", "d", "e"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202484
  description := "Rubi 4.17.3.0 1.2.2.4 #76"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#76"

theorem rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, hi1⟩, -, ⟨k2, hi2⟩, -, H1, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = 2 * (k2 : 𝕜) := by linear_combination 2 * hi2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : x ^ (2 * k2) = (x ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k2 : 𝕜)) (r := (x ^ k2) ^ 2) (2
      * k2) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hr1 := L.root_of_half _ _ k1 H10 (by ring)
  have hz2 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz2
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hz3 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H7 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -1 * d * e⁻¹) (e := 2 * (k2 : 𝕜) * 2⁻¹) (r := (-1 : 𝕜) ^ k2
      * d ^ k2 * (e ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (inv_ne_zero (H7)))
      (by ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * k2 = -k2 by ring, hz3])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H8 (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a
      * e ^ 2 + c * d ^ 2) ^ k1) k1 (H8)
      (by ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, ])
  have hz4 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H7 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H7)
      (by push_cast; ring) (hz4)
  have hz5 : (-1 : 𝕜) ^ (-k2) = ((-1 : 𝕜) ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz6 : d ^ (-k2) = (d ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H6 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := -1 * d * e⁻¹) (e := -1 * (2 * (k2 : 𝕜))
      * 2⁻¹) (r := ((-1 : 𝕜) ^ k2)⁻¹ * (d ^ k2)⁻¹
      * e ^ k2) (-k2) (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (inv_ne_zero (H7)))
      (by push_cast; ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * (-k2) = k2 by ring, hz5, hz6])
  have hz7 : (a * e ^ 2 + c * d ^ 2) ^ (-k1) = ((a * e ^ 2 + c
      * d ^ 2) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a * e ^ 2 + c * d ^ 2) ^ k1)⁻¹) (-k1) (H8)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, hz7])
  have hz8 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H7 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := e) (e := -2 * ((k1 : 𝕜) - 1 / 2) + -1
      * 1) (r := ((e ^ k1) ^ 2)⁻¹) (-(2 * k1)) (H7)
      (by push_cast; ring) (hz8)
  have hz9 : x ^ (-(2 * k2)) = ((x ^ k2) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H9) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (2 * (k2 : 𝕜))) (r := ((x ^ k2) ^ 2)⁻¹) (-(2
      * k2)) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz9)
  have hz10 : (a + c * x ^ 4) ^ (-k1) = ((a + c
      * x ^ 4) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a + c * x ^ 4) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz10)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))) (H11)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hp1.1, hp2.1⟩, ⟨⟨⟨H7, hp6.1⟩, hp7.1⟩, ⟨hp8.1, hp9.1⟩, hp10.1⟩, H11⟩,
      ⟨⟨⟨⟨H7, hp3.1⟩, hp4.1⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1 H7))⟩, ⟨H7, hp3.1⟩, hp4.1⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx2 : (a + c * x ^ 4) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : (a * e ^ 2 + c * d ^ 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : d ^ k2 ≠ 0 := (zpow_ne_zero k2 H6)
  have hx5 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
  have hx6 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H7)
  have hx7 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H9))
  have hx8 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
  have hx9 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hs1 := L.root_sq _ hr1
  generalize x ^ k2 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize e ^ k2 = X6 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X7 at *
  generalize e ^ k1 = X8 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (-1 * d * e⁻¹) (m * 2⁻¹) := by tauto
  have hp1 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp2 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  have hz2 := L.alg.ne_zero _ _ hp2
  have hx : P.powDefined x m := by tauto
  have hxz := L.alg.ne_zero _ _ hx
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz2 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hT2]
  clear hc hv hF
  generalize P.pow (-1 * d * e⁻¹) (m * 2⁻¹) = y0 at *
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) = y1 at *
  generalize P.pow (e) (2 * p) = y2 at *
  generalize P.pow x m = X at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (-1 * d * e⁻¹) (m * 2⁻¹) := by tauto
  have hp1 : P.powDefined (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp2 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  have hz2 := L.alg.ne_zero _ _ hp2
  have hx : P.powDefined x m := by tauto
  have hxz := L.alg.ne_zero _ _ hx
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz2 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hT2]
  clear hc hv hF
  generalize P.pow (-1 * d * e⁻¹) (m * 2⁻¹) = y0 at *
  generalize P.pow (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) = y1 at *
  generalize P.pow (e) (2 * p) = y2 at *
  generalize P.pow x m = X at *
  generalize P.pow (a + c * x ^ 4) p = W at *
  generalize I.root (a + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (-1 * d * e⁻¹) (m * 2⁻¹) := by tauto
  have hp1 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp2 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  have hz2 := L.alg.ne_zero _ _ hp2
  have hx : P.powDefined x m := by tauto
  have hxz := L.alg.ne_zero _ _ hx
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  obtain ⟨ho0, hw0⟩ := L.pow_neg_eq_inv_pow hp0 (e := -1 * m * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.pow_neg_eq_inv_pow hx (e := -1 * m) (by ring)
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz2 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1, hT2]
  clear hc hv hF
  generalize P.pow (-1 * d * e⁻¹) (m * 2⁻¹) = y0 at *
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) = y1 at *
  generalize P.pow (e) (2 * p) = y2 at *
  generalize P.pow x m = X at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (-1 * d * e⁻¹) (m * 2⁻¹) := by tauto
  have hp1 : P.powDefined (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp2 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  have hz2 := L.alg.ne_zero _ _ hp2
  have hx : P.powDefined x m := by tauto
  have hxz := L.alg.ne_zero _ _ hx
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  obtain ⟨ho0, hw0⟩ := L.pow_neg_eq_inv_pow hp0 (e := -1 * m * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.pow_neg_eq_inv_pow hx (e := -1 * m) (by ring)
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz2 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1, hT2]
  clear hc hv hF
  generalize P.pow (-1 * d * e⁻¹) (m * 2⁻¹) = y0 at *
  generalize P.pow (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) = y1 at *
  generalize P.pow (e) (2 * p) = y2 at *
  generalize P.pow x m = X at *
  generalize P.pow (a + c * x ^ 4) p = W at *
  generalize I.root (a + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (-1 * d * e⁻¹) (m * 2⁻¹) := by tauto
  have hp1 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp2 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  have hz2 := L.alg.ne_zero _ _ hp2
  have hx : P.powDefined x m := by tauto
  have hxz := L.alg.ne_zero _ _ hx
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  obtain ⟨ho0, hw0⟩ := L.pow_neg_eq_inv_pow hp1 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.pow_neg_eq_inv_pow hp2 (e := -2 * p) (by ring)
  obtain ⟨ho2, hw2⟩ := L.pow_neg_eq_inv_pow hT1 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  have hd0 : P.pow (e) (2 * p) * (I.root (c * a⁻¹) 2 * d + -1 * e) ≠ 0 := (mul_ne_zero hz2 hf0)
  have hd1 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := hf0
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1, hw2, hT2]
  clear hc hv hF
  generalize P.pow (-1 * d * e⁻¹) (m * 2⁻¹) = y0 at *
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) = y1 at *
  generalize P.pow (e) (2 * p) = y2 at *
  generalize P.pow x m = X at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : q0 * d + -1 * e = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule069XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (-1 * d * e⁻¹) (m * 2⁻¹) := by tauto
  have hp1 : P.powDefined (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp2 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  have hz2 := L.alg.ne_zero _ _ hp2
  have hx : P.powDefined x m := by tauto
  have hxz := L.alg.ne_zero _ _ hx
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  obtain ⟨ho0, hw0⟩ := L.pow_neg_eq_inv_pow hp1 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.pow_neg_eq_inv_pow hp2 (e := -2 * p) (by ring)
  obtain ⟨ho2, hw2⟩ := L.pow_neg_eq_inv_pow hT1 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  have hd0 : P.pow (e) (2 * p) * (I.root (c * a⁻¹) 2 * d + -1 * e) ≠ 0 := (mul_ne_zero hz2 hf0)
  have hd1 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := hf0
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1, hw2, hT2]
  clear hc hv hF
  generalize P.pow (-1 * d * e⁻¹) (m * 2⁻¹) = y0 at *
  generalize P.pow (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) = y1 at *
  generalize P.pow (e) (2 * p) = y2 at *
  generalize P.pow x m = X at *
  generalize P.pow (a + c * x ^ 4) p = W at *
  generalize I.root (a + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : q0 * d + -1 * e = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule070XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (-1 * d * e⁻¹) (m * 2⁻¹) := by tauto
  have hp1 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp2 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  have hz2 := L.alg.ne_zero _ _ hp2
  have hx : P.powDefined x m := by tauto
  have hxz := L.alg.ne_zero _ _ hx
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  obtain ⟨ho0, hw0⟩ := L.pow_neg_eq_inv_pow hp0 (e := -1 * m * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.pow_neg_eq_inv_pow hp1 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  obtain ⟨ho2, hw2⟩ := L.pow_neg_eq_inv_pow hp2 (e := -2 * p) (by ring)
  obtain ⟨ho3, hw3⟩ := L.pow_neg_eq_inv_pow hx (e := -1 * m) (by ring)
  obtain ⟨ho4, hw4⟩ := L.pow_neg_eq_inv_pow hT1 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  have hd0 : P.pow (e) (2 * p) * (I.root (c * a⁻¹) 2 * d + -1 * e) ≠ 0 := (mul_ne_zero hz2 hf0)
  have hd1 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := hf0
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1, hw2, hw3, hw4, hT2]
  clear hc hv hF
  generalize P.pow (-1 * d * e⁻¹) (m * 2⁻¹) = y0 at *
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) = y1 at *
  generalize P.pow (e) (2 * p) = y2 at *
  generalize P.pow x m = X at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : q0 * d + -1 * e = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule073XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (-1 * d * e⁻¹) (m * 2⁻¹) := by tauto
  have hp1 : P.powDefined (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp2 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  have hz2 := L.alg.ne_zero _ _ hp2
  have hx : P.powDefined x m := by tauto
  have hxz := L.alg.ne_zero _ _ hx
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  obtain ⟨ho0, hw0⟩ := L.pow_neg_eq_inv_pow hp0 (e := -1 * m * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.pow_neg_eq_inv_pow hp1 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  obtain ⟨ho2, hw2⟩ := L.pow_neg_eq_inv_pow hp2 (e := -2 * p) (by ring)
  obtain ⟨ho3, hw3⟩ := L.pow_neg_eq_inv_pow hx (e := -1 * m) (by ring)
  obtain ⟨ho4, hw4⟩ := L.pow_neg_eq_inv_pow hT1 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  have hd0 : P.pow (e) (2 * p) * (I.root (c * a⁻¹) 2 * d + -1 * e) ≠ 0 := (mul_ne_zero hz2 hf0)
  have hd1 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := hf0
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1, hw2, hw3, hw4, hT2]
  clear hc hv hF
  generalize P.pow (-1 * d * e⁻¹) (m * 2⁻¹) = y0 at *
  generalize P.pow (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) = y1 at *
  generalize P.pow (e) (2 * p) = y2 at *
  generalize P.pow x m = X at *
  generalize P.pow (a + c * x ^ 4) p = W at *
  generalize I.root (a + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : q0 * d + -1 * e = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule074XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

end OSR.Rubi
