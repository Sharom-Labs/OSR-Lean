module

public import OSR.Rubi.C4.S4_7_8.StatedOffLogarithmCut
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialLogarithm
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.PowerWeight
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.7.8: the substitution y = c x^n over ℂ, off the cut of ln(c x^n) -/

namespace OSR.Rubi.S4_7_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule11_offCut_weight {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule11_offCut.conditions rule11_offCut.body rule11_offCut.result rule11_offCut.integrals rule11_offCut.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule11_offCut_v2fractional_complex : CRule.HoldsFX rule11_offCut.heads rule11_offCut .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule11_offCut.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule11_offCut])
      (by simp [rule11_offCut]) (by decide) (by decide))
    fun E _ => rule11_offCut_weight (Laws.offLog E).pow (LogPower.offLog E) (Laws.offLog E).alg

theorem rule12_offCut_weight {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule12_offCut.conditions rule12_offCut.body rule12_offCut.result rule12_offCut.integrals rule12_offCut.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule12_offCut_v2fractional_complex : CRule.HoldsFX rule12_offCut.heads rule12_offCut .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule12_offCut.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule12_offCut])
      (by simp [rule12_offCut]) (by decide) (by decide))
    fun E _ => rule12_offCut_weight (Laws.offLog E).pow (LogPower.offLog E) (Laws.offLog E).alg

theorem rule23_offCut_weight {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule23_offCut.conditions rule23_offCut.body rule23_offCut.result rule23_offCut.integrals rule23_offCut.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule23_offCut_v2fractional_complex : CRule.HoldsFX rule23_offCut.heads rule23_offCut .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule23_offCut.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule23_offCut])
      (by simp [rule23_offCut]) (by decide) (by decide))
    fun E _ => rule23_offCut_weight (Laws.offLog E).pow (LogPower.offLog E) (Laws.offLog E).alg

theorem rule24_offCut_weight {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule24_offCut.conditions rule24_offCut.body rule24_offCut.result rule24_offCut.integrals rule24_offCut.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule24_offCut_v2fractional_complex : CRule.HoldsFX rule24_offCut.heads rule24_offCut .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule24_offCut.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule24_offCut])
      (by simp [rule24_offCut]) (by decide) (by decide))
    fun E _ => rule24_offCut_weight (Laws.offLog E).pow (LogPower.offLog E) (Laws.offLog E).alg

theorem rule31_offCut_weight {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule31_offCut.conditions rule31_offCut.body rule31_offCut.result rule31_offCut.integrals rule31_offCut.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule31_offCut_v2fractional_complex : CRule.HoldsFX rule31_offCut.heads rule31_offCut .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule31_offCut.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule31_offCut])
      (by simp [rule31_offCut]) (by decide) (by decide))
    fun E _ => rule31_offCut_weight (Laws.offLog E).pow (LogPower.offLog E) (Laws.offLog E).alg

theorem rule32_offCut_weight {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule32_offCut.conditions rule32_offCut.body rule32_offCut.result rule32_offCut.integrals rule32_offCut.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule32_offCut_v2fractional_complex : CRule.HoldsFX rule32_offCut.heads rule32_offCut .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule32_offCut.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule32_offCut])
      (by simp [rule32_offCut]) (by decide) (by decide))
    fun E _ => rule32_offCut_weight (Laws.offLog E).pow (LogPower.offLog E) (Laws.offLog E).alg

theorem rule35_offCut_weight {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule35_offCut.conditions rule35_offCut.body rule35_offCut.result rule35_offCut.integrals rule35_offCut.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule35_offCut_v2fractional_complex : CRule.HoldsFX rule35_offCut.heads rule35_offCut .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule35_offCut.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule35_offCut])
      (by simp [rule35_offCut]) (by decide) (by decide))
    fun E _ => rule35_offCut_weight (Laws.offLog E).pow (LogPower.offLog E) (Laws.offLog E).alg

theorem rule36_offCut_weight {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule36_offCut.conditions rule36_offCut.body rule36_offCut.result rule36_offCut.integrals rule36_offCut.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule36_offCut_v2fractional_complex : CRule.HoldsFX rule36_offCut.heads rule36_offCut .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule36_offCut.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule36_offCut])
      (by simp [rule36_offCut]) (by decide) (by decide))
    fun E _ => rule36_offCut_weight (Laws.offLog E).pow (LogPower.offLog E) (Laws.offLog E).alg

theorem rule41_offCut_weight {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule41_offCut.conditions rule41_offCut.body rule41_offCut.result rule41_offCut.integrals rule41_offCut.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule41_offCut_v2fractional_complex : CRule.HoldsFX rule41_offCut.heads rule41_offCut .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule41_offCut.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule41_offCut])
      (by simp [rule41_offCut]) (by decide) (by decide))
    fun E _ => rule41_offCut_weight (Laws.offLog E).pow (LogPower.offLog E) (Laws.offLog E).alg

theorem rule42_offCut_weight {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule42_offCut.conditions rule42_offCut.body rule42_offCut.result rule42_offCut.integrals rule42_offCut.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule42_offCut_v2fractional_complex : CRule.HoldsFX rule42_offCut.heads rule42_offCut .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule42_offCut.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule42_offCut])
      (by simp [rule42_offCut]) (by decide) (by decide))
    fun E _ => rule42_offCut_weight (Laws.offLog E).pow (LogPower.offLog E) (Laws.offLog E).alg

theorem rule47_offCut_weight {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule47_offCut.conditions rule47_offCut.body rule47_offCut.result rule47_offCut.integrals rule47_offCut.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule47_offCut_v2fractional_complex : CRule.HoldsFX rule47_offCut.heads rule47_offCut .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule47_offCut.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule47_offCut])
      (by simp [rule47_offCut]) (by decide) (by decide))
    fun E _ => rule47_offCut_weight (Laws.offLog E).pow (LogPower.offLog E) (Laws.offLog E).alg

theorem rule48_offCut_weight {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule48_offCut.conditions rule48_offCut.body rule48_offCut.result rule48_offCut.integrals rule48_offCut.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule48_offCut_v2fractional_complex : CRule.HoldsFX rule48_offCut.heads rule48_offCut .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule48_offCut.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule48_offCut])
      (by simp [rule48_offCut]) (by decide) (by decide))
    fun E _ => rule48_offCut_weight (Laws.offLog E).pow (LogPower.offLog E) (Laws.offLog E).alg

end OSR.Rubi.S4_7_8
