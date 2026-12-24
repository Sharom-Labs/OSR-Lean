module

public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.PowerWeight

@[expose] public section

/-! # The laws of `Weight.power` with an open part, over ℝ and over ℂ off the cut of the logarithm -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

theorem _root_.OSR.FractionalPower.LogPower.realWith (E : Ext ℝ) :
    LogPower (Interp.real.withExt E) (PowerExt.realWith E) :=
  ⟨LogPower.real.defined, LogPower.real.exp_ln⟩

theorem _root_.OSR.FractionalPower.LogPower.offLog (E : Ext ℂ) :
    LogPower (OSR.Toolkit.offLog E) (offLogPower E) :=
  ⟨fun _ _ h => .inl h, fun u q h =>
    (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h) q).trans (by rw [mul_comm]; rfl)⟩

end OSR.Toolkit
