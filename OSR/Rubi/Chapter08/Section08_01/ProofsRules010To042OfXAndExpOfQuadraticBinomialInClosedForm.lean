module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter08.Section08_01.StatedRules010To042
public import OSR.Toolkit.HypergeometricIntegrals
public import OSR.Toolkit.SquareRootCalc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ErrorFunctions

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerDerivativeLaws`), the error
functions (`ErrorDerivativeLaws`) and `HypergeometricPFQ` (`PFQCalc`); the statements over ℝ and over ℂ are its
instances. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜} {G : 𝕜 → 𝕜}

/-- `I` reads the head `s` as `G`, with `G' = 2/√π e^(c z²)` and `G 0 = 0`. -/
structure Section08_01.ErrorDerivativeLaws (I : FieldInterpretation 𝕜) (s : OpenMathSymbol) (G : 𝕜 → 𝕜) (c : 𝕜) : Prop where
  head : ∀ z, I.ext.head s [z] = G z
  dom : ∀ z, I.ext.headDefined s [z]
  zero : G 0 = 0
  deriv : ∀ z, HasDerivAt G (2 / I.root I.pi 2 * I.exp (c * z ^ 2)) z

theorem Section08_01.three_mul_inv_two_eq_three_halves : (3 : 𝕜) * 2⁻¹ = 3 / 2 := by norm_num

/-- `G(b x)/x = (2 b x/√π ₂F₂(1/2, 1/2; 3/2, 3/2; c b² x²))'`. -/
theorem Section08_01.hasDerivAt_hypergeometric_erf_div {s : OpenMathSymbol} {c : 𝕜} (ec : ErrorDerivativeLaws I s G c) (hc : HypergeometricPFQDerivativeLaws I F) (b t : 𝕜)
    (ht : t ≠ 0) :
    HasDerivAt (fun v => 2 * b * v * (I.root I.pi 2)⁻¹ *
      F {2⁻¹, 2⁻¹} {3 / 2, 3 / 2} (c * b ^ 2 * v ^ 2)) (G (b * t) * t⁻¹) t := by
  have h := (hc.odd (a := {2⁻¹}) (b := {3 / 2}) (by simp) (c * b ^ 2) t).const_mul
    (2 * b * (I.root I.pi 2)⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Multiset.insert_eq_cons]; ring)
  rw [hc.erf_eq_mul_hypergeometric ec.zero ec.deriv, show c * (b * t) ^ 2 = c * b ^ 2 * t ^ 2 by ring]
  field_simp

/-- `e^(k + d x²) G(b x) = (b eᵏ x²/√π ₂F₂(1, 1; 3/2, 2; d x²))'` if `d = -c b²`. -/
theorem Section08_01.hasDerivAt_hypergeometric_exp_mul_erf {s : OpenMathSymbol} {c k d : 𝕜} (ec : ErrorDerivativeLaws I s G c) (hc : HypergeometricPFQDerivativeLaws I F)
    (he : ∀ z, HasDerivAt I.exp (I.exp z) z) (hadd : ∀ y z, I.exp (y + z) = I.exp y * I.exp z)
    (h0 : I.exp 0 = 1) {b : 𝕜} (hd : d = -c * b ^ 2) (t : 𝕜) :
    HasDerivAt (fun v => b * I.exp k * v ^ 2 * (I.root I.pi 2)⁻¹ *
      F {1, 1} {3 / 2, 2} (d * v ^ 2)) (I.exp (k + d * t ^ 2) * G (b * t)) t := by
  have h := (hc.even (a := {1}) (b := {3 / 2}) (by simp) d t).const_mul
    (b * I.exp k * (I.root I.pi 2)⁻¹)
  have hs : ({3 / 2, 2} : Multiset 𝕜) = 2 ::ₘ {3 / 2} := Multiset.pair_comm _ _
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [hs, Multiset.insert_eq_cons]; ring)
  have h1 := hc.erf_mul_exp_eq_mul_hypergeometric he (fun z => by rw [← hadd, neg_add_cancel, h0]) (c' := -c) rfl
    ec.zero ec.deriv (b * t)
  rw [show -c * (b * t) ^ 2 = d * t ^ 2 by rw [hd]; ring] at h1
  rw [hadd]
  linear_combination (-I.exp k) * h1

/-- `e^(k + d x²) G(b x)/x = (2 b eᵏ x/√π ₂F₂(1/2, 1; 3/2, 3/2; d x²))'` if `d = -c b²`. -/
theorem Section08_01.hasDerivAt_hypergeometric_exp_mul_erf_div {s : OpenMathSymbol} {c k d : 𝕜} (ec : ErrorDerivativeLaws I s G c) (hc : HypergeometricPFQDerivativeLaws I F)
    (he : ∀ z, HasDerivAt I.exp (I.exp z) z) (hadd : ∀ y z, I.exp (y + z) = I.exp y * I.exp z)
    (h0 : I.exp 0 = 1) {b : 𝕜} (hd : d = -c * b ^ 2) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => 2 * b * I.exp k * v * (I.root I.pi 2)⁻¹ *
      F {2⁻¹, 1} {3 / 2, 3 / 2} (d * v ^ 2)) (I.exp (k + d * t ^ 2) * G (b * t) * t⁻¹) t := by
  have h := (hc.odd (a := {1}) (b := {3 / 2}) (by simp) d t).const_mul
    (2 * b * I.exp k * (I.root I.pi 2)⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Multiset.insert_eq_cons]; ring)
  have h1 := hc.erf_mul_exp_eq_mul_hypergeometric he (fun z => by rw [← hadd, neg_add_cancel, h0]) (c' := -c) rfl
    ec.zero ec.deriv (b * t)
  rw [show -c * (b * t) ^ 2 = d * t ^ 2 by rw [hd]; ring] at h1
  rw [hadd]
  field_simp at h1 ⊢
  linear_combination (-I.exp k) * h1

theorem Section08_01.allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real [Heads.erf, Heads.hypergeometricPFQ] ∧
    AllHeadsHaveMeaning HeadSemantics.real [Heads.erfi, Heads.hypergeometricPFQ] := by
  simp [AllHeadsHaveMeaning, Heads.erf, Heads.erfi, Heads.hypergeometricPFQ]

theorem Section08_01.allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex [Heads.erf, Heads.hypergeometricPFQ] ∧
    AllHeadsHaveMeaning HeadSemantics.complex [Heads.erfi, Heads.hypergeometricPFQ] := by
  simp [AllHeadsHaveMeaning, Heads.erf, Heads.erfi, Heads.hypergeometricPFQ]

theorem Section08_01.ErrorDerivativeLaws.erf_real {E : HeadInterpretation ℝ}
    (hE : E.Admits HeadSemantics.real [Heads.erf, Heads.hypergeometricPFQ]) :
    ErrorDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) ⟨"rubi1", "Erf"⟩ Heads.realErf (-1) := by
  have h := hE Heads.erf (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erf] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, by simp [Heads.realErf], fun z => by
    simpa using (ErfDerivativeLaws.real E).erf_deriv z⟩

theorem Section08_01.ErrorDerivativeLaws.erfi_real {E : HeadInterpretation ℝ}
    (hE : E.Admits HeadSemantics.real [Heads.erfi, Heads.hypergeometricPFQ]) :
    ErrorDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) ⟨"rubi1", "Erfi"⟩ Heads.realErfi 1 := by
  have h := hE Heads.erfi (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erfi] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, by simp [Heads.realErfi], fun z => by
    simpa using (ErfDerivativeLaws.real E).erfi_deriv z⟩

theorem Section08_01.ErrorDerivativeLaws.erf_complex {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex [Heads.erf, Heads.hypergeometricPFQ]) :
    ErrorDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) ⟨"rubi1", "Erf"⟩ Heads.complexErf (-1) := by
  have h := hE Heads.erf (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erf] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial,
    by simp [Heads.complexErf, ThirdParty.LeanDLMF.primitive], fun z => by
      simpa using (ErfDerivativeLaws.complex E).erf_deriv z⟩

theorem Section08_01.ErrorDerivativeLaws.erfi_complex {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex [Heads.erfi, Heads.hypergeometricPFQ]) :
    ErrorDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) ⟨"rubi1", "Erfi"⟩ Heads.complexErfi 1 := by
  have h := hE Heads.erfi (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erfi] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial,
    by simp [Heads.complexErfi, ThirdParty.LeanDLMF.primitive], fun z => by
      simpa using (ErfDerivativeLaws.complex E).erfi_deriv z⟩

theorem Section08_01.root_defined_pi_real (E : HeadInterpretation ℝ) :
    (FieldInterpretation.real.withHeadInterpretation E).rootDefined (FieldInterpretation.real.withHeadInterpretation E).pi 2 :=
  ((SquareRootLaws.real E).pos _ Real.pi_pos).1

theorem Section08_01.root_defined_pi_complex (E : HeadInterpretation ℂ) :
    (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (FieldInterpretation.complex.withHeadInterpretation E).pi 2 :=
  ((SquareRootLaws.complex E).pos (Real.pi : ℂ) ⟨by simp, by simp, by simpa using Real.pi_pos⟩).1

theorem rubi08_01Rule010ErfOverXClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : SquareRootLaws I) (hR : I.rootDefined I.pi 2)
    (ec : Section08_01.ErrorDerivativeLaws I ⟨"rubi1", "Erf"⟩ G (-1)) (hc : HypergeometricPFQDerivativeLaws I F) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_01Rule010ErfOverXClosedForm.conditions rubi08_01Rule010ErfOverXClosedForm.body rubi08_01Rule010ErfOverXClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_01Rule010ErfOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.head, ec.dom, hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two, R.pi_ne, hR, Section08_01.three_mul_inv_two_eq_three_halves, three_halves_ne_neg_natCast, two_ne_zero_of_trigAndExpLaws] at hcs hF ⊢
  have ht : t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.self_of_nhds
  simpa using Section08_01.hasDerivAt_hypergeometric_erf_div ec hc (env "b") t ht

theorem rubi08_01Rule012ErfiOverXClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : SquareRootLaws I) (hR : I.rootDefined I.pi 2)
    (ec : Section08_01.ErrorDerivativeLaws I ⟨"rubi1", "Erfi"⟩ G 1) (hc : HypergeometricPFQDerivativeLaws I F) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_01Rule012ErfiOverXClosedForm.conditions rubi08_01Rule012ErfiOverXClosedForm.body rubi08_01Rule012ErfiOverXClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_01Rule012ErfiOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.head, ec.dom, hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two, R.pi_ne, hR, Section08_01.three_mul_inv_two_eq_three_halves, three_halves_ne_neg_natCast, two_ne_zero_of_trigAndExpLaws] at hcs hF ⊢
  have ht : t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.self_of_nhds
  simpa using Section08_01.hasDerivAt_hypergeometric_erf_div ec hc (env "b") t ht

theorem rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : SquareRootLaws I) (hR : I.rootDefined I.pi 2)
    (ec : Section08_01.ErrorDerivativeLaws I ⟨"rubi1", "Erf"⟩ G (-1)) (hc : HypergeometricPFQDerivativeLaws I F)
    (he : ∀ z, HasDerivAt I.exp (I.exp z) z) (hadd : ∀ y z, I.exp (y + z) = I.exp y * I.exp z)
    (h0 : I.exp 0 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm.conditions rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm.body rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.head, ec.dom, hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two, R.pi_ne, hR, Section08_01.three_mul_inv_two_eq_three_halves, three_halves_ne_neg_natCast, two_ne_zero_of_trigAndExpLaws] at hcs hF ⊢
  obtain ⟨hd, -, -⟩ := hcs
  have h := Section08_01.hasDerivAt_hypergeometric_exp_mul_erf (k := env "c") ec hc he hadd h0 (b := env "b") (d := env "d")
    (by rw [hd]; ring) t
  rw [hd] at h ⊢
  simpa using h

theorem rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : SquareRootLaws I) (hR : I.rootDefined I.pi 2)
    (ec : Section08_01.ErrorDerivativeLaws I ⟨"rubi1", "Erfi"⟩ G 1) (hc : HypergeometricPFQDerivativeLaws I F)
    (he : ∀ z, HasDerivAt I.exp (I.exp z) z) (hadd : ∀ y z, I.exp (y + z) = I.exp y * I.exp z)
    (h0 : I.exp 0 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm.conditions rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm.body rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.head, ec.dom, hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two, R.pi_ne, hR, Section08_01.three_mul_inv_two_eq_three_halves, three_halves_ne_neg_natCast, two_ne_zero_of_trigAndExpLaws] at hcs hF ⊢
  obtain ⟨hd, -, -⟩ := hcs
  have h := Section08_01.hasDerivAt_hypergeometric_exp_mul_erf (k := env "c") ec hc he hadd h0 (b := env "b") (d := env "d")
    (by rw [hd]; ring) t
  rw [hd] at h ⊢
  simpa using h

theorem rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : SquareRootLaws I) (hR : I.rootDefined I.pi 2)
    (ec : Section08_01.ErrorDerivativeLaws I ⟨"rubi1", "Erf"⟩ G (-1)) (hc : HypergeometricPFQDerivativeLaws I F)
    (he : ∀ z, HasDerivAt I.exp (I.exp z) z) (hadd : ∀ y z, I.exp (y + z) = I.exp y * I.exp z)
    (h0 : I.exp 0 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm.conditions rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm.body rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.head, ec.dom, hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two, R.pi_ne, hR, Section08_01.three_mul_inv_two_eq_three_halves, three_halves_ne_neg_natCast, two_ne_zero_of_trigAndExpLaws] at hcs hF ⊢
  have ht : t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.self_of_nhds
  obtain ⟨hd, -, -⟩ := hcs
  have h := Section08_01.hasDerivAt_hypergeometric_exp_mul_erf_div (k := env "c") ec hc he hadd h0 (b := env "b") (d := env "d")
    (by rw [hd]; ring) ht
  rw [hd] at h ⊢
  simpa using h

theorem rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : SquareRootLaws I) (hR : I.rootDefined I.pi 2)
    (ec : Section08_01.ErrorDerivativeLaws I ⟨"rubi1", "Erfi"⟩ G 1) (hc : HypergeometricPFQDerivativeLaws I F)
    (he : ∀ z, HasDerivAt I.exp (I.exp z) z) (hadd : ∀ y z, I.exp (y + z) = I.exp y * I.exp z)
    (h0 : I.exp 0 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm.conditions rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm.body rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.head, ec.dom, hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two, R.pi_ne, hR, Section08_01.three_mul_inv_two_eq_three_halves, three_halves_ne_neg_natCast, two_ne_zero_of_trigAndExpLaws] at hcs hF ⊢
  have ht : t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.self_of_nhds
  obtain ⟨hd, -, -⟩ := hcs
  have h := Section08_01.hasDerivAt_hypergeometric_exp_mul_erf_div (k := env "c") ec hc he hadd h0 (b := env "b") (d := env "d")
    (by rw [hd]; ring) ht
  rw [hd] at h ⊢
  simpa using h

theorem rubi08_01Rule010ErfOverXClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule010ErfOverXClosedForm.heads rubi08_01Rule010ErfOverXClosedForm .real :=
  ⟨Section08_01.allHeadsHaveMeaning_real.1, fun E hE => rubi08_01Rule010ErfOverXClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (SquareRootLaws.real E)
    (Section08_01.root_defined_pi_real E) (.erf_real hE) (.real (.tail _ (.head _)) hE)⟩

theorem rubi08_01Rule010ErfOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule010ErfOverXClosedForm.heads rubi08_01Rule010ErfOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_01.allHeadsHaveMeaning_complex.1, fun E hE => rubi08_01Rule010ErfOverXClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SquareRootLaws.complex E)
    (Section08_01.root_defined_pi_complex E) (.erf_complex hE) (.complex (.tail _ (.head _)) hE)⟩

theorem rubi08_01Rule012ErfiOverXClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule012ErfiOverXClosedForm.heads rubi08_01Rule012ErfiOverXClosedForm .real :=
  ⟨Section08_01.allHeadsHaveMeaning_real.2, fun E hE => rubi08_01Rule012ErfiOverXClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (SquareRootLaws.real E)
    (Section08_01.root_defined_pi_real E) (.erfi_real hE) (.real (.tail _ (.head _)) hE)⟩

theorem rubi08_01Rule012ErfiOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule012ErfiOverXClosedForm.heads rubi08_01Rule012ErfiOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_01.allHeadsHaveMeaning_complex.2, fun E hE => rubi08_01Rule012ErfiOverXClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SquareRootLaws.complex E)
    (Section08_01.root_defined_pi_complex E) (.erfi_complex hE) (.complex (.tail _ (.head _)) hE)⟩

theorem rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm.heads rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm .real :=
  ⟨Section08_01.allHeadsHaveMeaning_real.1, fun E hE => rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (SquareRootLaws.real E)
    (Section08_01.root_defined_pi_real E) (.erf_real hE) (.real (.tail _ (.head _)) hE) Real.hasDerivAt_exp
    Real.exp_add Real.exp_zero⟩

theorem rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm.heads rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_01.allHeadsHaveMeaning_complex.1, fun E hE => rubi08_01Rule028ExpOfQuadraticBinomialTimesErfClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SquareRootLaws.complex E)
    (Section08_01.root_defined_pi_complex E) (.erf_complex hE) (.complex (.tail _ (.head _)) hE) Complex.hasDerivAt_exp
    Complex.exp_add Complex.exp_zero⟩

theorem rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm.heads rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm .real :=
  ⟨Section08_01.allHeadsHaveMeaning_real.2, fun E hE => rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (SquareRootLaws.real E)
    (Section08_01.root_defined_pi_real E) (.erfi_real hE) (.real (.tail _ (.head _)) hE) Real.hasDerivAt_exp
    Real.exp_add Real.exp_zero⟩

theorem rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm.heads rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_01.allHeadsHaveMeaning_complex.2, fun E hE => rubi08_01Rule030ExpOfQuadraticBinomialTimesErfiClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SquareRootLaws.complex E)
    (Section08_01.root_defined_pi_complex E) (.erfi_complex hE) (.complex (.tail _ (.head _)) hE) Complex.hasDerivAt_exp
    Complex.exp_add Complex.exp_zero⟩

theorem rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm.heads rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm .real :=
  ⟨Section08_01.allHeadsHaveMeaning_real.1, fun E hE => rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (SquareRootLaws.real E)
    (Section08_01.root_defined_pi_real E) (.erf_real hE) (.real (.tail _ (.head _)) hE) Real.hasDerivAt_exp
    Real.exp_add Real.exp_zero⟩

theorem rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm.heads rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_01.allHeadsHaveMeaning_complex.1, fun E hE => rubi08_01Rule040ExpOfQuadraticBinomialTimesErfOverXClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SquareRootLaws.complex E)
    (Section08_01.root_defined_pi_complex E) (.erf_complex hE) (.complex (.tail _ (.head _)) hE) Complex.hasDerivAt_exp
    Complex.exp_add Complex.exp_zero⟩

theorem rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm.heads rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm .real :=
  ⟨Section08_01.allHeadsHaveMeaning_real.2, fun E hE => rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (SquareRootLaws.real E)
    (Section08_01.root_defined_pi_real E) (.erfi_real hE) (.real (.tail _ (.head _)) hE) Real.hasDerivAt_exp
    Real.exp_add Real.exp_zero⟩

theorem rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm.heads rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_01.allHeadsHaveMeaning_complex.2, fun E hE => rubi08_01Rule042ExpOfQuadraticBinomialTimesErfiOverXClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (SquareRootLaws.complex E)
    (Section08_01.root_defined_pi_complex E) (.erfi_complex hE) (.complex (.tail _ (.head _)) hE) Complex.hasDerivAt_exp
    Complex.exp_add Complex.exp_zero⟩

end

end OSR.Rubi
