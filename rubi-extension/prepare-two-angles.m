(* Preparation for the Part 1 fallback, after the released integration rules
   have had their turn. This is not an Int downvalue. It returns the source
   unchanged when its two-head affine match fails. Reductions are valid on
   the original source domain; preparation does not fill canceled poles.
   Lean: AnglePair.head_normal_form, AnglePair.reflect, AngleCalculus.two_angles. *)

TwoAngleIntegerNormalForm[expr_, x_Symbol] := Module[
  {items, powers, heads, angles, slopes, constants, circular, odd, orders,
   s, c, ordersOf},
  circular = {Sin, Cos, Tan, Cot, Sec, Csc};
  items = If[Head[expr] === Times, List @@ expr, {expr}];
  If[Length[items] != 2, Return[expr]];
  powers = If[Head[#] === Power, List @@ #, {#, 1}] & /@ items;
  If[! AllTrue[powers, IntegerQ[Last[#]] && Length[First[#]] == 1 &],
    Return[expr]];
  heads = Head[First[#]] & /@ powers;
  If[AllTrue[heads, MemberQ[circular, #] &],
    {s, c} = {Sin, Cos},
    If[! AllTrue[heads, MemberQ[{Sinh, Cosh, Tanh, Coth, Sech, Csch}, #] &], Return[expr]];
    {s, c} = {Sinh, Cosh}];
  angles = First[First[#]] & /@ powers;
  If[! AllTrue[angles, PolynomialQ[#, x] && Exponent[#, x] <= 1 &], Return[expr]];
  constants = Coefficient[#, x, 0] & /@ angles;
  slopes = Coefficient[#, x, 1] & /@ angles;
  If[! FreeQ[{constants, slopes}, x], Return[expr]];
  If[EqQ[First[slopes], 0] && EqQ[Last[slopes], 0], Return[expr]];
  ordersOf[h_, n_] := Switch[h,
    Sin|Sinh, {n, 0}, Cos|Cosh, {0, n}, Tan|Tanh, {n, -n},
    Cot|Coth, {-n, n}, Sec|Sech, {0, -n}, Csc|Csch, {-n, 0}];
  orders = MapThread[ordersOf, {heads, Last /@ powers}];
  odd = 1;
  If[! EqQ[Last[slopes], First[slopes]],
    If[! EqQ[Last[slopes], -First[slopes]], Return[expr]];
    angles[[2]] = -Last[constants] + First[slopes]*x;
    odd = (-1)^orders[[2, 1]]];
  odd * (Times @@ MapThread[s[#1]^#2[[1]] c[#1]^#2[[2]] &, {angles, orders}])
]
