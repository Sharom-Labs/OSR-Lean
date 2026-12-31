(* Extends the released Rubi file 1.2.2.7.m. This rule is not part of released Rubi. *)

(* integration.rubiExtension01_02_02_07WeightedConic *)
Int[(A_.+B_.*x_^2+C_.*x_^4)*(d_.+e_.*x_^2)^q_/(a_.+b_.*x_^2+c_.*x_^4)^2, x_Symbol] :=
  With[{h = 1-e*x^2},
    With[{t = d*x^2/h},
      Subst[Int[((A+B*t+C*t^2)*(d+e*t)^(q+1/2)/(a+b*t+c*t^2)^2)/h, x], x, x/Sqrt[d+e*x^2]]]] /;
  FreeQ[{a,b,c,d,e,A,B,C,q},x] && NeQ[d,0] && IntegerQ[q+1/2]
