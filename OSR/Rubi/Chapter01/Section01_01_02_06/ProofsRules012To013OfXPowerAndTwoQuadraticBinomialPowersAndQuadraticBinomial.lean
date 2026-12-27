module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_06.StatedRules001To020
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.QuadraticBinomialReductionCopies

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate : CalculusRule := {rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion with
  id := rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.id ++ "Nondegenerate", conditions := [] ++ [.ne (.var "e") (.int 0), .eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]}

/-- `rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion` with `f / g ^ 2` for the release's `f / e ^ 2`. -/
def rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected : CalculusRule := {rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion with
  id := rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.id ++ "Corrected"
  result := .app2 .add (.app2 .mul (.var "e") (.var "I1")) (.app2 .mul (.app2 .mul (.var "f")
    (.pow (.pow (.var "g") (.int 2)) (.int (-1)))) (.var "I2"))}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Condition.Holds,Defined,eval,i2,im] from tmp
  have scale : env "f"*env "e"^2=env "f"*env "g"^2 := by
    have tmp := guards (rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Condition.Holds,Defined,eval,i2,im] from tmp
  rcases hm : I.toInt? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm] at hs
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp] at hs
  have vp := (I.toInt?_eq _ _).1 hp
  rcases hq : I.toInt? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp,hq] at hs
  have vq := (I.toInt?_eq _ _).1 hq
  have sm : I.toInt? (env "m"+(2:K))=some (jm+(2:ℤ)) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  constructor
  · intro j mem
    esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm,assignmentWithIntegralValues,nz]
    · have h := (h1.const_mul ((env "e"))).add (h2.const_mul (((env "f")*(((env "e")^2)⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm,assignmentWithIntegralValues]
      · esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm]
        have dom : jm<0 → (env "g"*t)≠0 := by simpa only [ne_eq,mul_eq_zero,not_or] using (show jm<0 → env "g"≠0 ∧ t≠0 by tauto)
        rw [Toolkit.zpow_add_two_of_defined (env "g"*t) jm dom]
        generalize (env "a"+env "b"*t^2)^jp = P
        generalize (env "c"+env "d"*t^2)^jq = Q
        generalize (env "g"*t)^jm = W
        field_simp [nz]
        linear_combination W*P*Q*t^2*scale

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.Holds .real := rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.Holds .complex := rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_of_laws_integer_exponents [CharZero K] (I : FieldInterpretation K) : ¬ ReductionHolds I "x" (rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.conditions ++ [.ne (.var "e") (.int 0)]) rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.body rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.result rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals := by
  let sample := fun s:String => if s="e" then 2 else (1:K)
  intro valid
  have gs : ∀ c ∈ (rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.conditions ++ [.ne (.var "e") (.int 0)]), c.Holds I sample := by norm_num [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some]
  have hf : ∀ᶠ z in 𝓝 (1:K), Defined I (Function.update sample "x" z) rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.body := by
    filter_upwards [] with z 
    norm_num [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some] at *
  have slopes : ∀ h ∈ rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals, HasDerivAt ((fun (_ : String) (v : K) => 4*v) h.1)
      (eval I (Function.update sample "x" 1) h.2) 1 := by
    intro h hh
    simp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion] at hh
    rcases hh with rfl|rfl <;> convert (hasDerivAt_id' (1:K)).const_mul 4 using 1 <;> norm_num [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some]
  have hh := ((valid sample gs 1 hf).2 (fun (_ : String) (v : K) => 4*v) slopes).2
  have got : HasDerivAt (fun v:K => 2*(4*v)+(2^2:K)⁻¹*(4*v)) 12 1 := by
    convert hh using 1 <;> norm_num [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some,assignmentWithIntegralValues]
  have actual := (((hasDerivAt_id' (1:K)).const_mul 4).const_mul 2).add (((hasDerivAt_id' (1:K)).const_mul 4).const_mul ((2^2:K)⁻¹))
  have no := got.unique actual
  norm_num at no

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_real_integer_exponents : ¬ rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.Holds .real := by
  intro h
  apply rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_of_laws_integer_exponents FieldInterpretation.real
  intro ρ gs
  apply h ρ
  intro c hc
  exact gs c (List.mem_append_left _ hc)

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_complex_integer_exponents : ¬ rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.Holds .complex := by
  intro h
  apply rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_of_laws_integer_exponents FieldInterpretation.complex
  intro ρ gs
  apply h ρ
  intro c hc
  exact gs c (List.mem_append_left _ hc)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.6 #12: rewriting as the same integral. -/
theorem rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated.conditions
      rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated.body rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated.result
      rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated_holds_real : rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated_holds_complex : rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.6 #13: the factor `e + f x^2` is distributed when `e^2 = g^2` or `f = 0`. -/
theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.body
      rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hg⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  refine ⟨⟨⟨⟨hX, hA⟩, hC⟩, ⟨hX.mono fun x h => K.defined_add_two h, hA⟩, hC⟩,
    fun Φ h1 h2 => ⟨Or.inl (pow_ne_zero 2 he), ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_two m hX0]
  have key : f * (e ^ 2)⁻¹ * (g * t) ^ 2 = f * t ^ 2 := by
    rcases hg with hg | rfl
    · rw [mul_pow, ← hg]
      field_simp
    · simp
  generalize P.pow (g * t) m = X
  linear_combination X * P.pow (a + b * t ^ 2) p * P.pow (c + d * t ^ 2) q * key

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #13: the factor `e + f x^2` is distributed, with `g^2` for the release's `e^2`. -/
theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected.conditions rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected.body
      rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected.result rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  refine ⟨⟨⟨⟨hX, hA⟩, hC⟩, ⟨hX.mono fun x h => K.defined_add_two h, hA⟩, hC⟩,
    fun Φ h1 h2 => ⟨Or.inl (pow_ne_zero 2 (left_ne_zero_of_mul hX0)), ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_two m hX0]
  have key : f * (g ^ 2)⁻¹ * (g * t) ^ 2 = f * t ^ 2 := by
    have hg := left_ne_zero_of_mul hX0
    field_simp
  generalize P.pow (g * t) m = X
  linear_combination X * P.pow (a + b * t ^ 2) p * P.pow (c + d * t ^ 2) q * key

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected_holds_real : rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected_holds_complex : rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
