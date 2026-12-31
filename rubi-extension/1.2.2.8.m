(* Extends the released Rubi file 1.2.2.8.m. These rules are not part of released Rubi. *)

(* Send squarefree half-orders to the released rules for (d+e*x)^m*(f+g*x)^n*(a+b*x+c*x^2)^p, with one root
   for each factor. The ratio of sheets is locally constant. *)

(* integration.rubiExtension01_02_02_08LinearReciprocal *)
Int[x_^m_*(A_.+B_.*x_^2)*(d_.+e_.*x_^2)^q_*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = 1/(d+e*x^2), t = (1-d*x)/(e*x)},
    With[{v = e-d*e*u, w = c+(b*e-2*c*d)*u+(a*e^2-b*d*e+c*d^2)*u^2},
      ConditionalExpression[
        (Sqrt[v]*Sqrt[w]/(e^2*u^2*x*Sqrt[d+e*x^2]*Sqrt[a+b*x^2+c*x^4]))*
          Subst[Int[-(e*t^(m/2)*(A+B*t)*(d+e*t)^(q+1/2)*(a+b*t+c*t^2)^(p+1/2))/(2*Sqrt[e-d*e*x]*Sqrt[c+(b*e-2*c*d)*x+(a*e^2-b*d*e+c*d^2)*x^2]),x],x,u],
        Unequal[x,0] && Unequal[v,0] && Less[Abs[Arg[v]],Pi] &&
        Unequal[w,0] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,A,B,p,q,m},x] && NeQ[a*c*d*e,0] && NeQ[b^2-4*a*c,0] && NeQ[a-b*d/e+c*(d/e)^2,0] && IntegerQ[q+1/2] && IntegerQ[p+1/2] && IntegerQ[m/2]

(* integration.rubiExtension01_02_02_08QuadraticReciprocal *)
Int[x_^m_*(A_.+B_.*x_^2+C_.*x_^4)*(d_.+e_.*x_^2)^q_*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = 1/(d+e*x^2), t = (1-d*x)/(e*x)},
    With[{v = e-d*e*u, w = c+(b*e-2*c*d)*u+(a*e^2-b*d*e+c*d^2)*u^2},
      ConditionalExpression[
        (Sqrt[v]*Sqrt[w]/(e^2*u^2*x*Sqrt[d+e*x^2]*Sqrt[a+b*x^2+c*x^4]))*
          Subst[Int[-(e*t^(m/2)*(A+B*t+C*t^2)*(d+e*t)^(q+1/2)*(a+b*t+c*t^2)^(p+1/2))/(2*Sqrt[e-d*e*x]*Sqrt[c+(b*e-2*c*d)*x+(a*e^2-b*d*e+c*d^2)*x^2]),x],x,u],
        Unequal[x,0] && Unequal[v,0] && Less[Abs[Arg[v]],Pi] &&
        Unequal[w,0] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,A,B,C,p,q,m},x] && NeQ[a*c*d*e,0] && NeQ[b^2-4*a*c,0] && NeQ[a-b*d/e+c*(d/e)^2,0] && IntegerQ[q+1/2] && IntegerQ[p+1/2] && IntegerQ[m/2]

(* integration.rubiExtension01_02_02_08CubicReciprocal *)
Int[x_^m_*(A_.+B_.*x_^2+C_.*x_^4+D_.*x_^6)*(d_.+e_.*x_^2)^q_*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = 1/(d+e*x^2), t = (1-d*x)/(e*x)},
    With[{v = e-d*e*u, w = c+(b*e-2*c*d)*u+(a*e^2-b*d*e+c*d^2)*u^2},
      ConditionalExpression[
        (Sqrt[v]*Sqrt[w]/(e^2*u^2*x*Sqrt[d+e*x^2]*Sqrt[a+b*x^2+c*x^4]))*
          Subst[Int[-(e*t^(m/2)*(A+B*t+C*t^2+D*t^3)*(d+e*t)^(q+1/2)*(a+b*t+c*t^2)^(p+1/2))/(2*Sqrt[e-d*e*x]*Sqrt[c+(b*e-2*c*d)*x+(a*e^2-b*d*e+c*d^2)*x^2]),x],x,u],
        Unequal[x,0] && Unequal[v,0] && Less[Abs[Arg[v]],Pi] &&
        Unequal[w,0] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,A,B,C,D,p,q,m},x] && NeQ[a*c*d*e,0] && NeQ[b^2-4*a*c,0] && NeQ[a-b*d/e+c*(d/e)^2,0] && IntegerQ[q+1/2] && IntegerQ[p+1/2] && IntegerQ[m/2]

(* integration.rubiExtension01_02_02_08PureLinearReciprocal *)
Int[x_^m_*(A_.+B_.*x_^2)*(d_.+e_.*x_^2)^q_*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = 1/(d+e*x^2), t = (1-d*x)/(e*x)},
    With[{v = e-d*e*u, w = c-2*c*d*u+(a*e^2+c*d^2)*u^2},
      ConditionalExpression[
        (Sqrt[v]*Sqrt[w]/(e^2*u^2*x*Sqrt[d+e*x^2]*Sqrt[a+c*x^4]))*
          Subst[Int[-(e*t^(m/2)*(A+B*t)*(d+e*t)^(q+1/2)*(a+c*t^2)^(p+1/2))/(2*Sqrt[e-d*e*x]*Sqrt[c-2*c*d*x+(a*e^2+c*d^2)*x^2]),x],x,u],
        Unequal[x,0] && Unequal[v,0] && Less[Abs[Arg[v]],Pi] &&
        Unequal[w,0] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,c,d,e,A,B,p,q,m},x] && NeQ[a*c*d*e,0] && NeQ[-4*a*c,0] && NeQ[a+c*(d/e)^2,0] && IntegerQ[q+1/2] && IntegerQ[p+1/2] && IntegerQ[m/2]

(* integration.rubiExtension01_02_02_08PureQuadraticReciprocal *)
Int[x_^m_*(A_.+B_.*x_^2+C_.*x_^4)*(d_.+e_.*x_^2)^q_*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = 1/(d+e*x^2), t = (1-d*x)/(e*x)},
    With[{v = e-d*e*u, w = c-2*c*d*u+(a*e^2+c*d^2)*u^2},
      ConditionalExpression[
        (Sqrt[v]*Sqrt[w]/(e^2*u^2*x*Sqrt[d+e*x^2]*Sqrt[a+c*x^4]))*
          Subst[Int[-(e*t^(m/2)*(A+B*t+C*t^2)*(d+e*t)^(q+1/2)*(a+c*t^2)^(p+1/2))/(2*Sqrt[e-d*e*x]*Sqrt[c-2*c*d*x+(a*e^2+c*d^2)*x^2]),x],x,u],
        Unequal[x,0] && Unequal[v,0] && Less[Abs[Arg[v]],Pi] &&
        Unequal[w,0] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,c,d,e,A,B,C,p,q,m},x] && NeQ[a*c*d*e,0] && NeQ[-4*a*c,0] && NeQ[a+c*(d/e)^2,0] && IntegerQ[q+1/2] && IntegerQ[p+1/2] && IntegerQ[m/2]

(* integration.rubiExtension01_02_02_08PureCubicReciprocal *)
Int[x_^m_*(A_.+B_.*x_^2+C_.*x_^4+D_.*x_^6)*(d_.+e_.*x_^2)^q_*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = 1/(d+e*x^2), t = (1-d*x)/(e*x)},
    With[{v = e-d*e*u, w = c-2*c*d*u+(a*e^2+c*d^2)*u^2},
      ConditionalExpression[
        (Sqrt[v]*Sqrt[w]/(e^2*u^2*x*Sqrt[d+e*x^2]*Sqrt[a+c*x^4]))*
          Subst[Int[-(e*t^(m/2)*(A+B*t+C*t^2+D*t^3)*(d+e*t)^(q+1/2)*(a+c*t^2)^(p+1/2))/(2*Sqrt[e-d*e*x]*Sqrt[c-2*c*d*x+(a*e^2+c*d^2)*x^2]),x],x,u],
        Unequal[x,0] && Unequal[v,0] && Less[Abs[Arg[v]],Pi] &&
        Unequal[w,0] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,c,d,e,A,B,C,D,p,q,m},x] && NeQ[a*c*d*e,0] && NeQ[-4*a*c,0] && NeQ[a+c*(d/e)^2,0] && IntegerQ[q+1/2] && IntegerQ[p+1/2] && IntegerQ[m/2]

(* integration.rubiExtension01_02_02_08CubicUnshiftedReciprocal *)
Int[(A_.+B_.*x_^2+C_.*x_^4+D_.*x_^6)*(d_.+e_.*x_^2)^q_*(a_.+b_.*x_^2+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = 1/(d+e*x^2), t = (1-d*x)/(e*x)},
    With[{v = e-d*e*u, w = c+(b*e-2*c*d)*u+(a*e^2-b*d*e+c*d^2)*u^2},
      ConditionalExpression[
        (Sqrt[v]*Sqrt[w]/(e^2*u^2*x*Sqrt[d+e*x^2]*Sqrt[a+b*x^2+c*x^4]))*
          Subst[Int[-(e*(A+B*t+C*t^2+D*t^3)*(d+e*t)^(q+1/2)*(a+b*t+c*t^2)^(p+1/2))/(2*Sqrt[e-d*e*x]*Sqrt[c+(b*e-2*c*d)*x+(a*e^2-b*d*e+c*d^2)*x^2]),x],x,u],
        Unequal[x,0] && Unequal[v,0] && Less[Abs[Arg[v]],Pi] &&
        Unequal[w,0] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,A,B,C,D,p,q},x] && NeQ[a*c*d*e,0] && NeQ[b^2-4*a*c,0] && NeQ[a-b*d/e+c*(d/e)^2,0] && IntegerQ[q+1/2] && IntegerQ[p+1/2]

(* integration.rubiExtension01_02_02_08PureCubicUnshiftedReciprocal *)
Int[(A_.+B_.*x_^2+C_.*x_^4+D_.*x_^6)*(d_.+e_.*x_^2)^q_*(a_.+c_.*x_^4)^p_, x_Symbol] :=
  With[{u = 1/(d+e*x^2), t = (1-d*x)/(e*x)},
    With[{v = e-d*e*u, w = c-2*c*d*u+(a*e^2+c*d^2)*u^2},
      ConditionalExpression[
        (Sqrt[v]*Sqrt[w]/(e^2*u^2*x*Sqrt[d+e*x^2]*Sqrt[a+c*x^4]))*
          Subst[Int[-(e*(A+B*t+C*t^2+D*t^3)*(d+e*t)^(q+1/2)*(a+c*t^2)^(p+1/2))/(2*Sqrt[e-d*e*x]*Sqrt[c-2*c*d*x+(a*e^2+c*d^2)*x^2]),x],x,u],
        Unequal[x,0] && Unequal[v,0] && Less[Abs[Arg[v]],Pi] &&
        Unequal[w,0] && Less[Abs[Arg[w]],Pi]]]] /;
  FreeQ[{a,c,d,e,A,B,C,D,p,q},x] && NeQ[a*c*d*e,0] && NeQ[-4*a*c,0] && NeQ[a+c*(d/e)^2,0] && IntegerQ[q+1/2] && IntegerQ[p+1/2]
