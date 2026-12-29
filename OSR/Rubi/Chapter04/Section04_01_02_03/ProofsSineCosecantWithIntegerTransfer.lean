module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules001To036
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Moving an integral cosecant power across a sine denominator

The shift `p - n` preserves the original sine power's domain when `n` is
integral. The source scaled sine base is nonzero, which also makes the
written scalar `g^n` defined. Neither of those facts needs a stationary
self-equality test on a power of `g`.
-/

namespace OSR.Rubi

open OSR.Calculus

/-- The source power enforces a nonzero `g`; the integer shift preserves definedness. -/
def rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder : CalculusRule := { rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting with
  id := "integration.rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m:29"
  conditions := [.int (.var "n")] }

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.3 #29: rewriting as another integral. -/
theorem rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (csc : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder.conditions
      rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder.body
      rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder.result rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb4⟩, hb2, hb3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb2.mono fun x h => csc _ h
  have e1 (z : 𝕜) (h : I.sin z ≠ 0) :
      c + d * I.fn .csc z = (d + c * I.sin z) * (I.sin z)⁻¹ := by
    rw [tri.2.2.1]
    field_simp
    ring
  have hb1k := hb1.mono fun x h => K.defined_add_int (-k) h
  push_cast at hb1k
  have hg0 := left_ne_zero_of_mul (K.ne_zero _ _ hb1.self_of_nhds)
  have hg1 := K.int_defined _ k hg0
  refine ⟨⟨⟨hb1k, hb4⟩, (hb3.and hs).mono fun x h => K.int_defined _ k
    (left_ne_zero_of_mul (e1 _ h.2 ▸ K.ne_zero _ _ h.1))⟩, fun Φ h1 => ⟨hg1, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hs0 := hs.self_of_nhds
  have hb0 := K.ne_zero _ _ hb1.self_of_nhds
  have h2 := K.pow_add_int _ p (-k) hb0
  push_cast at h2
  rw [e1 _ hs0, h2]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_neg]
  have h3 := zpow_ne_zero k hg0
  have h4 := zpow_ne_zero k hs0
  field_simp

theorem rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder_holds_real : rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined

theorem rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder_holds_off_all_cuts : rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder.HoldsOffAllCuts .complex :=
  rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined


theorem rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder_holds_complex : rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder_holds_off_all_cuts

end

open OSR OSR.Calculus OSR.FractionalPower

/-- No stationary tests on the two powers of the scale are needed. -/
noncomputable def sineCosecantIntegerSample (v : String) : ℝ :=
  if v = "e" then Real.pi / 2 else if v = "p" then 1 / 2 else 1

theorem rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder_instance :
    let r := rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real sineCosecantIntegerSample c) ∧
    DefinedWithPowers .real PowerExtension.real (Function.update sineCosecantIntegerSample "x" 0) r.body := by
  norm_num [rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAtIntegerCosecantOrder, rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, sineCosecantIntegerSample,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, Function.update, Toolkit.intValue_real_one, RealFunctions.csc]

end OSR.Rubi
