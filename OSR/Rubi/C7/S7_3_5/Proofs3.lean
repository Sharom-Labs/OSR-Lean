module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_3_5.Stated
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.5: the substitution y = c + d x, over ℝ and over ℂ -/

namespace OSR.Rubi.S7_3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_listRule1_subst (K : PowerCalc I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P rule1_listRule1.x rule1_listRule1.conditions rule1_listRule1.body rule1_listRule1.result rule1_listRule1.integrals rule1_listRule1.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc hb v => .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .linear_self)))
      (.var rfl) (by decide)

theorem rule1_listRule1_v2fractional_real : CRule.HoldsFX rule1_listRule1.heads rule1_listRule1 .real :=
  ⟨by simp [Supported, rule1_listRule1.heads], fun E _ => rule1_listRule1_subst (PowerCalc.realWith E) (PowerAlg.realWith E)⟩

theorem rule1_listRule1_v2fractional_complex : CRule.HoldsFX rule1_listRule1.heads rule1_listRule1 .complex :=
  ⟨by simp [Supported, rule1_listRule1.heads], fun E _ => rule1_listRule1_subst (PowerCalc.complexWith E) (PowerAlg.complexWith E)⟩

theorem rule1_listRule1Section7_3_2_subst (K : PowerCalc I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P rule1_listRule1Section7_3_2.x rule1_listRule1Section7_3_2.conditions rule1_listRule1Section7_3_2.body rule1_listRule1Section7_3_2.result rule1_listRule1Section7_3_2.integrals rule1_listRule1Section7_3_2.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc hb v => .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .linear_self)))
      (.var rfl) (by decide)

theorem rule1_listRule1Section7_3_2_v2fractional_real : CRule.HoldsFX rule1_listRule1Section7_3_2.heads rule1_listRule1Section7_3_2 .real :=
  ⟨by simp [Supported, rule1_listRule1Section7_3_2.heads], fun E _ => rule1_listRule1Section7_3_2_subst (PowerCalc.realWith E) (PowerAlg.realWith E)⟩

theorem rule1_listRule1Section7_3_2_v2fractional_complex : CRule.HoldsFX rule1_listRule1Section7_3_2.heads rule1_listRule1Section7_3_2 .complex :=
  ⟨by simp [Supported, rule1_listRule1Section7_3_2.heads], fun E _ => rule1_listRule1Section7_3_2_subst (PowerCalc.complexWith E) (PowerAlg.complexWith E)⟩

theorem rule2_listRule2_subst (K : PowerCalc I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P rule2_listRule2.x rule2_listRule2.conditions rule2_listRule2.body rule2_listRule2.result rule2_listRule2.integrals rule2_listRule2.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc hb v => .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .linear_self (.int _) (by decide)))))
      (.var rfl) (by decide)

theorem rule2_listRule2_v2fractional_real : CRule.HoldsFX rule2_listRule2.heads rule2_listRule2 .real :=
  ⟨by simp [Supported, rule2_listRule2.heads], fun E _ => rule2_listRule2_subst (PowerCalc.realWith E) (PowerAlg.realWith E)⟩

theorem rule2_listRule2_v2fractional_complex : CRule.HoldsFX rule2_listRule2.heads rule2_listRule2 .complex :=
  ⟨by simp [Supported, rule2_listRule2.heads], fun E _ => rule2_listRule2_subst (PowerCalc.complexWith E) (PowerAlg.complexWith E)⟩

theorem rule2_listRule2Section7_3_2_subst (K : PowerCalc I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P rule2_listRule2Section7_3_2.x rule2_listRule2Section7_3_2.conditions rule2_listRule2Section7_3_2.body rule2_listRule2Section7_3_2.result rule2_listRule2Section7_3_2.integrals rule2_listRule2Section7_3_2.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc hb v => .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .linear_self (.int _) (by decide)))))
      (.var rfl) (by decide)

theorem rule2_listRule2Section7_3_2_v2fractional_real : CRule.HoldsFX rule2_listRule2Section7_3_2.heads rule2_listRule2Section7_3_2 .real :=
  ⟨by simp [Supported, rule2_listRule2Section7_3_2.heads], fun E _ => rule2_listRule2Section7_3_2_subst (PowerCalc.realWith E) (PowerAlg.realWith E)⟩

theorem rule2_listRule2Section7_3_2_v2fractional_complex : CRule.HoldsFX rule2_listRule2Section7_3_2.heads rule2_listRule2Section7_3_2 .complex :=
  ⟨by simp [Supported, rule2_listRule2Section7_3_2.heads], fun E _ => rule2_listRule2Section7_3_2_subst (PowerCalc.complexWith E) (PowerAlg.complexWith E)⟩

/-- `rule18_listRule18` with `-C/d²` for `C/d²` in the remaining integral. The conditions say that `A + B x + C x²` is
`(C/d²) ((c + d x)² - 1)`. -/
def rule18_listRule18_corrected : CRule := {rule18_listRule18 with
  id := rule18_listRule18.id ++ "_corrected"
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "C") (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  conditions := [.eq (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "c") (.int 2)) (.int (-1)))),
    .eq (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "C")),
    .ne (.var "d") (.int 0)]}

/-- The heads `rule18_listRule18_corrected` uses. -/
noncomputable def rule18_listRule18_corrected.heads : List OSR.HeadSem := []

theorem rule18_listRule18_corrected_subst (K : PowerCalc I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P rule18_listRule18_corrected.x rule18_listRule18_corrected.conditions rule18_listRule18_corrected.body rule18_listRule18_corrected.result rule18_listRule18_corrected.integrals rule18_listRule18_corrected.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic K hb (by simp [DefinedF]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat] at h
        linear_combination -h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat] at h₁ h₂
        simp [evalF, show rule18_listRule18_corrected.x = "x" from rfl, K.pow_ofNat, K.pow_neg_one, hb]
        field_simp
        linear_combination -h₁ + env "c" * h₂))
      (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .linear_self (.int _) (by decide)))))
      (.var rfl) (by decide))

theorem rule18_listRule18_corrected_v2fractional_real : CRule.HoldsFX rule18_listRule18_corrected.heads rule18_listRule18_corrected .real :=
  ⟨by simp [Supported, rule18_listRule18_corrected.heads], fun E _ => rule18_listRule18_corrected_subst (PowerCalc.realWith E) (PowerAlg.realWith E)⟩

theorem rule18_listRule18_corrected_v2fractional_complex : CRule.HoldsFX rule18_listRule18_corrected.heads rule18_listRule18_corrected .complex :=
  ⟨by simp [Supported, rule18_listRule18_corrected.heads], fun E _ => rule18_listRule18_corrected_subst (PowerCalc.complexWith E) (PowerAlg.complexWith E)⟩

/-- `rule18_listRule18Section7_3_2` with `-C/d²` for `C/d²` in the remaining integral. The conditions say that `A + B x + C x²` is
`(C/d²) ((c + d x)² - 1)`. -/
def rule18_listRule18Section7_3_2_corrected : CRule := {rule18_listRule18Section7_3_2 with
  id := rule18_listRule18Section7_3_2.id ++ "_corrected"
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "C") (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  conditions := [.eq (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "c") (.int 2)) (.int (-1)))),
    .eq (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "C")),
    .ne (.var "d") (.int 0)]}

/-- The heads `rule18_listRule18Section7_3_2_corrected` uses. -/
noncomputable def rule18_listRule18Section7_3_2_corrected.heads : List OSR.HeadSem := []

theorem rule18_listRule18Section7_3_2_corrected_subst (K : PowerCalc I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P rule18_listRule18Section7_3_2_corrected.x rule18_listRule18Section7_3_2_corrected.conditions rule18_listRule18Section7_3_2_corrected.body rule18_listRule18Section7_3_2_corrected.result rule18_listRule18Section7_3_2_corrected.integrals rule18_listRule18Section7_3_2_corrected.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic K hb (by simp [DefinedF]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat] at h
        linear_combination -h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat] at h₁ h₂
        simp [evalF, show rule18_listRule18Section7_3_2_corrected.x = "x" from rfl, K.pow_ofNat, K.pow_neg_one, hb]
        field_simp
        linear_combination -h₁ + env "c" * h₂))
      (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .linear_self (.int _) (by decide)))))
      (.var rfl) (by decide))

theorem rule18_listRule18Section7_3_2_corrected_v2fractional_real : CRule.HoldsFX rule18_listRule18Section7_3_2_corrected.heads rule18_listRule18Section7_3_2_corrected .real :=
  ⟨by simp [Supported, rule18_listRule18Section7_3_2_corrected.heads], fun E _ => rule18_listRule18Section7_3_2_corrected_subst (PowerCalc.realWith E) (PowerAlg.realWith E)⟩

theorem rule18_listRule18Section7_3_2_corrected_v2fractional_complex : CRule.HoldsFX rule18_listRule18Section7_3_2_corrected.heads rule18_listRule18Section7_3_2_corrected .complex :=
  ⟨by simp [Supported, rule18_listRule18Section7_3_2_corrected.heads], fun E _ => rule18_listRule18Section7_3_2_corrected_subst (PowerCalc.complexWith E) (PowerAlg.complexWith E)⟩

end OSR.Rubi.S7_3_5
