(* Extends the released Rubi file 1.2.2.7.m. This rule is not part of released Rubi. *)

(* integration.rubiExtension01_02_02_07WeightedConic *)
Int[(A_.+B_.*x_^2+C_.*x_^4)*(d_.+e_.*x_^2)^q_*(a_.+b_.*x_^2+c_.*x_^4)^(-2), x_Symbol] :=
  With[{h = 1-e*x^2},
    With[{t = d*x^2/h},
      Subst[Int[((A+B*t+C*t^2)*(d+e*t)^(q+1/2)/(a+b*t+c*t^2)^2)/h, x], x, x/Sqrt[d+e*x^2]]]] /;
  FreeQ[{a,b,c,d,e,A,B,C,q},x] && NeQ[d,0] && IntegerQ[q+1/2]

(* integration.rubiExtension01_02_02_07WeightedConicPure *)
Int[(A_.+B_.*x_^2+C_.*x_^4)*(d_.+e_.*x_^2)^q_*(a_.+c_.*x_^4)^(-2), x_Symbol] :=
  With[{h = 1-e*x^2},
    With[{t = d*x^2/h},
      Subst[Int[((A+B*t+C*t^2)*(d+e*t)^(q+1/2)/(a+c*t^2)^2)/h, x], x, x/Sqrt[d+e*x^2]]]] /;
  FreeQ[{a,c,d,e,A,B,C,q},x] && NeQ[d,0] && IntegerQ[q+1/2]

(* integration.rubiExtension01_02_02_07WeightedSymbolic *)
Int[(A_.+B_.*x_^2+C_.*x_^4)*(d_.+e_.*x_^2)^q_*(a_.+b_.*x_^2+c_.*x_^4)^(-2), x_Symbol] :=
  With[{delta = Sqrt[b^2-4*a*c]},
    With[{r = (-b+delta)/(2*c), s = (-b-delta)/(2*c)},
      With[{wr = A+B*r+C*r^2, ws = A+B*s+C*s^2, z = -e*x^2/d},
        ConditionalExpression[
          (d^q/c^2)*( (((B+2*C*r)*(r-s)-2*wr)/(r-s)^3/(-r))*(x*AppellF1[1/2,-q,1,3/2,z,x^2/r])
                   + (wr/((r-s)^2*r^2))*(x*AppellF1[1/2,-q,2,3/2,z,x^2/r])
                   + (((B+2*C*s)*(s-r)-2*ws)/(s-r)^3/(-s))*(x*AppellF1[1/2,-q,1,3/2,z,x^2/s])
                   + (ws/((s-r)^2*s^2))*(x*AppellF1[1/2,-q,2,3/2,z,x^2/s])),
          Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
          Unequal[1-x^2/r,0] && Less[Abs[Arg[1-x^2/r]],Pi] &&
          Unequal[1-x^2/s,0] && Less[Abs[Arg[1-x^2/s]],Pi]]]]] /;
  FreeQ[{a,b,c,d,e,A,B,C,q},x] && GtQ[d,0] && NeQ[a,0] && NeQ[c,0] && NeQ[b^2-4*a*c,0] && Not[IntegerQ[2*q]]

(* integration.rubiExtension01_02_02_07LinearSymbolic *)
Int[(A_.+B_.*x_^2)*(d_.+e_.*x_^2)^q_*(a_.+b_.*x_^2+c_.*x_^4)^(-2), x_Symbol] :=
  With[{delta = Sqrt[b^2-4*a*c]},
    With[{r = (-b+delta)/(2*c), s = (-b-delta)/(2*c)},
      With[{wr = A+B*r+0*r^2, ws = A+B*s+0*s^2, z = -e*x^2/d},
        ConditionalExpression[
          (d^q/c^2)*( (((B+2*0*r)*(r-s)-2*wr)/(r-s)^3/(-r))*(x*AppellF1[1/2,-q,1,3/2,z,x^2/r])
                   + (wr/((r-s)^2*r^2))*(x*AppellF1[1/2,-q,2,3/2,z,x^2/r])
                   + (((B+2*0*s)*(s-r)-2*ws)/(s-r)^3/(-s))*(x*AppellF1[1/2,-q,1,3/2,z,x^2/s])
                   + (ws/((s-r)^2*s^2))*(x*AppellF1[1/2,-q,2,3/2,z,x^2/s])),
          Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
          Unequal[1-x^2/r,0] && Less[Abs[Arg[1-x^2/r]],Pi] &&
          Unequal[1-x^2/s,0] && Less[Abs[Arg[1-x^2/s]],Pi]]]]] /;
  FreeQ[{a,b,c,d,e,A,B,q},x] && GtQ[d,0] && NeQ[a,0] && NeQ[c,0] && NeQ[b^2-4*a*c,0] && Not[IntegerQ[2*q]]

(* integration.rubiExtension01_02_02_07PureWeightedSymbolic *)
Int[(A_.+B_.*x_^2+C_.*x_^4)*(d_.+e_.*x_^2)^q_*(a_.+c_.*x_^4)^(-2), x_Symbol] :=
  With[{delta = Sqrt[-4*a*c]},
    With[{r = (-0+delta)/(2*c), s = (-0-delta)/(2*c)},
      With[{wr = A+B*r+C*r^2, ws = A+B*s+C*s^2, z = -e*x^2/d},
        ConditionalExpression[
          (d^q/c^2)*( (((B+2*C*r)*(r-s)-2*wr)/(r-s)^3/(-r))*(x*AppellF1[1/2,-q,1,3/2,z,x^2/r])
                   + (wr/((r-s)^2*r^2))*(x*AppellF1[1/2,-q,2,3/2,z,x^2/r])
                   + (((B+2*C*s)*(s-r)-2*ws)/(s-r)^3/(-s))*(x*AppellF1[1/2,-q,1,3/2,z,x^2/s])
                   + (ws/((s-r)^2*s^2))*(x*AppellF1[1/2,-q,2,3/2,z,x^2/s])),
          Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
          Unequal[1-x^2/r,0] && Less[Abs[Arg[1-x^2/r]],Pi] &&
          Unequal[1-x^2/s,0] && Less[Abs[Arg[1-x^2/s]],Pi]]]]] /;
  FreeQ[{a,c,d,e,A,B,C,q},x] && GtQ[d,0] && NeQ[a,0] && NeQ[c,0] && NeQ[-4*a*c,0] && Not[IntegerQ[2*q]]

(* integration.rubiExtension01_02_02_07PureLinearSymbolic *)
Int[(A_.+B_.*x_^2)*(d_.+e_.*x_^2)^q_*(a_.+c_.*x_^4)^(-2), x_Symbol] :=
  With[{delta = Sqrt[-4*a*c]},
    With[{r = (-0+delta)/(2*c), s = (-0-delta)/(2*c)},
      With[{wr = A+B*r+0*r^2, ws = A+B*s+0*s^2, z = -e*x^2/d},
        ConditionalExpression[
          (d^q/c^2)*( (((B+2*0*r)*(r-s)-2*wr)/(r-s)^3/(-r))*(x*AppellF1[1/2,-q,1,3/2,z,x^2/r])
                   + (wr/((r-s)^2*r^2))*(x*AppellF1[1/2,-q,2,3/2,z,x^2/r])
                   + (((B+2*0*s)*(s-r)-2*ws)/(s-r)^3/(-s))*(x*AppellF1[1/2,-q,1,3/2,z,x^2/s])
                   + (ws/((s-r)^2*s^2))*(x*AppellF1[1/2,-q,2,3/2,z,x^2/s])),
          Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
          Unequal[1-x^2/r,0] && Less[Abs[Arg[1-x^2/r]],Pi] &&
          Unequal[1-x^2/s,0] && Less[Abs[Arg[1-x^2/s]],Pi]]]]] /;
  FreeQ[{a,c,d,e,A,B,q},x] && GtQ[d,0] && NeQ[a,0] && NeQ[c,0] && NeQ[-4*a*c,0] && Not[IntegerQ[2*q]]
