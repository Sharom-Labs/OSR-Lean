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
        With[{ar = ((B+2*C*r)*(r-s)-2*wr)/(r-s)^3/(-r), br = wr/((r-s)^2*r^2),
               as = ((B+2*C*s)*(s-r)-2*ws)/(s-r)^3/(-s), bs = ws/((s-r)^2*s^2)},
          ConditionalExpression[
            (d^q/c^2)*(If[EqQ[ar,0],0,ar*x*AppellF1[1/2,-q,1,3/2,z,x^2/r]]
                     + If[EqQ[br,0],0,br*x*AppellF1[1/2,-q,2,3/2,z,x^2/r]]
                     + If[EqQ[as,0],0,as*x*AppellF1[1/2,-q,1,3/2,z,x^2/s]]
                     + If[EqQ[bs,0],0,bs*x*AppellF1[1/2,-q,2,3/2,z,x^2/s]]),
            Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
            Unequal[1-x^2/r,0] && ((EqQ[ar,0] && EqQ[br,0]) || Less[Abs[Arg[1-x^2/r]],Pi]) &&
            Unequal[1-x^2/s,0] && ((EqQ[as,0] && EqQ[bs,0]) || Less[Abs[Arg[1-x^2/s]],Pi])]]]]] /;
  FreeQ[{a,b,c,d,e,A,B,C,q},x] && GtQ[d,0] && NeQ[a,0] && NeQ[c,0] && NeQ[b^2-4*a*c,0] && Not[IntegerQ[2*q]]

(* integration.rubiExtension01_02_02_07LinearSymbolic *)
Int[(A_.+B_.*x_^2)*(d_.+e_.*x_^2)^q_*(a_.+b_.*x_^2+c_.*x_^4)^(-2), x_Symbol] :=
   With[{delta = Sqrt[b^2-4*a*c]},
    With[{r = (-b+delta)/(2*c), s = (-b-delta)/(2*c)},
      With[{wr = A+B*r+0*r^2, ws = A+B*s+0*s^2, z = -e*x^2/d},
        With[{ar = ((B+2*0*r)*(r-s)-2*wr)/(r-s)^3/(-r), br = wr/((r-s)^2*r^2),
               as = ((B+2*0*s)*(s-r)-2*ws)/(s-r)^3/(-s), bs = ws/((s-r)^2*s^2)},
          ConditionalExpression[
            (d^q/c^2)*(If[EqQ[ar,0],0,ar*x*AppellF1[1/2,-q,1,3/2,z,x^2/r]]
                     + If[EqQ[br,0],0,br*x*AppellF1[1/2,-q,2,3/2,z,x^2/r]]
                     + If[EqQ[as,0],0,as*x*AppellF1[1/2,-q,1,3/2,z,x^2/s]]
                     + If[EqQ[bs,0],0,bs*x*AppellF1[1/2,-q,2,3/2,z,x^2/s]]),
            Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
            Unequal[1-x^2/r,0] && ((EqQ[ar,0] && EqQ[br,0]) || Less[Abs[Arg[1-x^2/r]],Pi]) &&
            Unequal[1-x^2/s,0] && ((EqQ[as,0] && EqQ[bs,0]) || Less[Abs[Arg[1-x^2/s]],Pi])]]]]] /;
  FreeQ[{a,b,c,d,e,A,B,q},x] && GtQ[d,0] && NeQ[a,0] && NeQ[c,0] && NeQ[b^2-4*a*c,0] && Not[IntegerQ[2*q]]

(* integration.rubiExtension01_02_02_07PureWeightedSymbolic *)
Int[(A_.+B_.*x_^2+C_.*x_^4)*(d_.+e_.*x_^2)^q_*(a_.+c_.*x_^4)^(-2), x_Symbol] :=
   With[{delta = Sqrt[-4*a*c]},
    With[{r = (-0+delta)/(2*c), s = (-0-delta)/(2*c)},
      With[{wr = A+B*r+C*r^2, ws = A+B*s+C*s^2, z = -e*x^2/d},
        With[{ar = ((B+2*C*r)*(r-s)-2*wr)/(r-s)^3/(-r), br = wr/((r-s)^2*r^2),
               as = ((B+2*C*s)*(s-r)-2*ws)/(s-r)^3/(-s), bs = ws/((s-r)^2*s^2)},
          ConditionalExpression[
            (d^q/c^2)*(If[EqQ[ar,0],0,ar*x*AppellF1[1/2,-q,1,3/2,z,x^2/r]]
                     + If[EqQ[br,0],0,br*x*AppellF1[1/2,-q,2,3/2,z,x^2/r]]
                     + If[EqQ[as,0],0,as*x*AppellF1[1/2,-q,1,3/2,z,x^2/s]]
                     + If[EqQ[bs,0],0,bs*x*AppellF1[1/2,-q,2,3/2,z,x^2/s]]),
            Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
            Unequal[1-x^2/r,0] && ((EqQ[ar,0] && EqQ[br,0]) || Less[Abs[Arg[1-x^2/r]],Pi]) &&
            Unequal[1-x^2/s,0] && ((EqQ[as,0] && EqQ[bs,0]) || Less[Abs[Arg[1-x^2/s]],Pi])]]]]] /;
  FreeQ[{a,c,d,e,A,B,C,q},x] && GtQ[d,0] && NeQ[a,0] && NeQ[c,0] && NeQ[-4*a*c,0] && Not[IntegerQ[2*q]]

(* integration.rubiExtension01_02_02_07PureLinearSymbolic *)
Int[(A_.+B_.*x_^2)*(d_.+e_.*x_^2)^q_*(a_.+c_.*x_^4)^(-2), x_Symbol] :=
   With[{delta = Sqrt[-4*a*c]},
    With[{r = (-0+delta)/(2*c), s = (-0-delta)/(2*c)},
      With[{wr = A+B*r+0*r^2, ws = A+B*s+0*s^2, z = -e*x^2/d},
        With[{ar = ((B+2*0*r)*(r-s)-2*wr)/(r-s)^3/(-r), br = wr/((r-s)^2*r^2),
               as = ((B+2*0*s)*(s-r)-2*ws)/(s-r)^3/(-s), bs = ws/((s-r)^2*s^2)},
          ConditionalExpression[
            (d^q/c^2)*(If[EqQ[ar,0],0,ar*x*AppellF1[1/2,-q,1,3/2,z,x^2/r]]
                     + If[EqQ[br,0],0,br*x*AppellF1[1/2,-q,2,3/2,z,x^2/r]]
                     + If[EqQ[as,0],0,as*x*AppellF1[1/2,-q,1,3/2,z,x^2/s]]
                     + If[EqQ[bs,0],0,bs*x*AppellF1[1/2,-q,2,3/2,z,x^2/s]]),
            Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
            Unequal[1-x^2/r,0] && ((EqQ[ar,0] && EqQ[br,0]) || Less[Abs[Arg[1-x^2/r]],Pi]) &&
            Unequal[1-x^2/s,0] && ((EqQ[as,0] && EqQ[bs,0]) || Less[Abs[Arg[1-x^2/s]],Pi])]]]]] /;
  FreeQ[{a,c,d,e,A,B,q},x] && GtQ[d,0] && NeQ[a,0] && NeQ[c,0] && NeQ[-4*a*c,0] && Not[IntegerQ[2*q]]

(* Send squarefree half-orders to the released rules for (d+e*x)^m*(f+g*x)^n*(a+b*x+c*x^2)^p, with one root
   for each factor. The ratio of sheets is locally constant. *)

(* integration.rubiExtension01_02_02_07LinearReciprocal *)
Int[(A_.+B_.*x_^2)*(d_.+e_.*x_^2)^q_*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = 1/(d+e*x^2), t = (1-d*x)/(e*x)},
    With[{v = e-d*e*u, w = c+(b*e-2*c*d)*u+(a*e^2-b*d*e+c*d^2)*u^2},
      ConditionalExpression[
        (Sqrt[v]*Sqrt[w]/(e^2*u^2*x*Sqrt[d+e*x^2]*Sqrt[a+b*x^2+c*x^4]))*
          Subst[Int[-(e*(A+B*t)*(d+e*t)^(q+1/2)*(a+b*t+c*t^2)^(p+1/2))/(2*Sqrt[e-d*e*x]*Sqrt[c+(b*e-2*c*d)*x+(a*e^2-b*d*e+c*d^2)*x^2]),x],x,u],
        Unequal[x,0] && Unequal[v,0] && Less[Abs[Arg[v]],Pi] &&
        Unequal[w,0] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,A,B,p,q},x] && NeQ[a*c*d*e,0] && NeQ[b^2-4*a*c,0] && NeQ[a-b*d/e+c*(d/e)^2,0] && IntegerQ[q+1/2] && IntegerQ[p+1/2]

(* integration.rubiExtension01_02_02_07QuadraticReciprocal *)
Int[(A_.+B_.*x_^2+C_.*x_^4)*(d_.+e_.*x_^2)^q_*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = 1/(d+e*x^2), t = (1-d*x)/(e*x)},
    With[{v = e-d*e*u, w = c+(b*e-2*c*d)*u+(a*e^2-b*d*e+c*d^2)*u^2},
      ConditionalExpression[
        (Sqrt[v]*Sqrt[w]/(e^2*u^2*x*Sqrt[d+e*x^2]*Sqrt[a+b*x^2+c*x^4]))*
          Subst[Int[-(e*(A+B*t+C*t^2)*(d+e*t)^(q+1/2)*(a+b*t+c*t^2)^(p+1/2))/(2*Sqrt[e-d*e*x]*Sqrt[c+(b*e-2*c*d)*x+(a*e^2-b*d*e+c*d^2)*x^2]),x],x,u],
        Unequal[x,0] && Unequal[v,0] && Less[Abs[Arg[v]],Pi] &&
        Unequal[w,0] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,A,B,C,p,q},x] && NeQ[a*c*d*e,0] && NeQ[b^2-4*a*c,0] && NeQ[a-b*d/e+c*(d/e)^2,0] && IntegerQ[q+1/2] && IntegerQ[p+1/2]

(* integration.rubiExtension01_02_02_07PureLinearReciprocal *)
Int[(A_.+B_.*x_^2)*(d_.+e_.*x_^2)^q_*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = 1/(d+e*x^2), t = (1-d*x)/(e*x)},
    With[{v = e-d*e*u, w = c-2*c*d*u+(a*e^2+c*d^2)*u^2},
      ConditionalExpression[
        (Sqrt[v]*Sqrt[w]/(e^2*u^2*x*Sqrt[d+e*x^2]*Sqrt[a+c*x^4]))*
          Subst[Int[-(e*(A+B*t)*(d+e*t)^(q+1/2)*(a+c*t^2)^(p+1/2))/(2*Sqrt[e-d*e*x]*Sqrt[c-2*c*d*x+(a*e^2+c*d^2)*x^2]),x],x,u],
        Unequal[x,0] && Unequal[v,0] && Less[Abs[Arg[v]],Pi] &&
        Unequal[w,0] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,c,d,e,A,B,p,q},x] && NeQ[a*c*d*e,0] && NeQ[-4*a*c,0] && NeQ[a+c*(d/e)^2,0] && IntegerQ[q+1/2] && IntegerQ[p+1/2]

(* integration.rubiExtension01_02_02_07PureQuadraticReciprocal *)
Int[(A_.+B_.*x_^2+C_.*x_^4)*(d_.+e_.*x_^2)^q_*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = 1/(d+e*x^2), t = (1-d*x)/(e*x)},
    With[{v = e-d*e*u, w = c-2*c*d*u+(a*e^2+c*d^2)*u^2},
      ConditionalExpression[
        (Sqrt[v]*Sqrt[w]/(e^2*u^2*x*Sqrt[d+e*x^2]*Sqrt[a+c*x^4]))*
          Subst[Int[-(e*(A+B*t+C*t^2)*(d+e*t)^(q+1/2)*(a+c*t^2)^(p+1/2))/(2*Sqrt[e-d*e*x]*Sqrt[c-2*c*d*x+(a*e^2+c*d^2)*x^2]),x],x,u],
        Unequal[x,0] && Unequal[v,0] && Less[Abs[Arg[v]],Pi] &&
        Unequal[w,0] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,c,d,e,A,B,C,p,q},x] && NeQ[a*c*d*e,0] && NeQ[-4*a*c,0] && NeQ[a+c*(d/e)^2,0] && IntegerQ[q+1/2] && IntegerQ[p+1/2]
