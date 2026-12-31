(* Extends 3.5 Miscellaneous logarithms.m; these rules are not part of released Rubi.
   Try these exponential charts after released exact forms and before
   generic logarithm parts. *)

(* integration.rubiExtension03_05TanLogExponentialBase *)
Int[Log[a_+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],w=a+b*Tan[c+d*x]},
    With[{u=(-(a-b*I))*z/(a+b*I),v=-z},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])-PolyLog[2,u]/(2*I*d)+PolyLog[2,v]/(2*I*d),
        Unequal[Cos[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a+b*I),0]

(* integration.rubiExtension03_05TanLogExponentialBaseChartDR *)
Int[Log[a_+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],zr=Exp[-2*I*c-2*I*d*x],w=a+b*Tan[c+d*x]},
    With[{u=(-(a-b*I))*z/(a+b*I),v=-zr},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])+(2*I*d)*x^2/2-PolyLog[2,u]/(2*I*d)-PolyLog[2,v]/(2*I*d),
        Unequal[Cos[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a+b*I),0]

(* integration.rubiExtension03_05TanLogExponentialBaseChartRD *)
Int[Log[a_+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],zr=Exp[-2*I*c-2*I*d*x],w=a+b*Tan[c+d*x]},
    With[{u=(a+b*I)*zr/(-(a-b*I)),v=-z},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])-(2*I*d)*x^2/2+PolyLog[2,u]/(2*I*d)+PolyLog[2,v]/(2*I*d),
        Unequal[Cos[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(-(a-b*I))*z/(a+b*I),0]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a+b*I),0]

(* integration.rubiExtension03_05TanLogExponentialBaseChartRR *)
Int[Log[a_+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],zr=Exp[-2*I*c-2*I*d*x],w=a+b*Tan[c+d*x]},
    With[{u=(a+b*I)*zr/(-(a-b*I)),v=-zr},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])+PolyLog[2,u]/(2*I*d)-PolyLog[2,v]/(2*I*d),
        Unequal[Cos[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(-(a-b*I))*z/(a+b*I),0]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a+b*I),0]


(* integration.rubiExtension03_05TanLogExponentialWeight *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],w=a+b*Tan[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(-(a-b*I))*z/(a+b*I),v=-z},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Cos[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a+b*I),0]

(* integration.rubiExtension03_05TanLogExponentialWeightChartDR *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],zr=Exp[-2*I*c-2*I*d*x],w=a+b*Tan[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(-(a-b*I))*z/(a+b*I),v=-zr},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])+(2*I*d)*(e+f*x)^(m+2)/(f^2*(m+1)*(m+2))+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Cos[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a+b*I),0]

(* integration.rubiExtension03_05TanLogExponentialWeightChartRD *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],zr=Exp[-2*I*c-2*I*d*x],w=a+b*Tan[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a+b*I)*zr/(-(a-b*I)),v=-z},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])-(2*I*d)*(e+f*x)^(m+2)/(f^2*(m+1)*(m+2))+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Cos[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(-(a-b*I))*z/(a+b*I),0]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a+b*I),0]

(* integration.rubiExtension03_05TanLogExponentialWeightChartRR *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],zr=Exp[-2*I*c-2*I*d*x],w=a+b*Tan[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a+b*I)*zr/(-(a-b*I)),v=-zr},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Cos[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(-(a-b*I))*z/(a+b*I),0]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a+b*I),0]


(* integration.rubiExtension03_05CotLogExponentialBase *)
Int[Log[a_+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],w=a+b*Cot[c+d*x]},
    With[{u=(a+b*I)*z/(a-b*I),v=z},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])-PolyLog[2,u]/(2*I*d)+PolyLog[2,v]/(2*I*d),
        Unequal[Sin[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b*I),0]

(* integration.rubiExtension03_05CotLogExponentialBaseChartDR *)
Int[Log[a_+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],zr=Exp[-2*I*c-2*I*d*x],w=a+b*Cot[c+d*x]},
    With[{u=(a+b*I)*z/(a-b*I),v=zr},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])+(2*I*d)*x^2/2-PolyLog[2,u]/(2*I*d)-PolyLog[2,v]/(2*I*d),
        Unequal[Sin[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b*I),0]

(* integration.rubiExtension03_05CotLogExponentialBaseChartRD *)
Int[Log[a_+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],zr=Exp[-2*I*c-2*I*d*x],w=a+b*Cot[c+d*x]},
    With[{u=(a-b*I)*zr/(a+b*I),v=z},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])-(2*I*d)*x^2/2+PolyLog[2,u]/(2*I*d)+PolyLog[2,v]/(2*I*d),
        Unequal[Sin[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(a+b*I)*z/(a-b*I),0]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b*I),0]

(* integration.rubiExtension03_05CotLogExponentialBaseChartRR *)
Int[Log[a_+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],zr=Exp[-2*I*c-2*I*d*x],w=a+b*Cot[c+d*x]},
    With[{u=(a-b*I)*zr/(a+b*I),v=zr},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])+PolyLog[2,u]/(2*I*d)-PolyLog[2,v]/(2*I*d),
        Unequal[Sin[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(a+b*I)*z/(a-b*I),0]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b*I),0]


(* integration.rubiExtension03_05CotLogExponentialWeight *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],w=a+b*Cot[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a+b*I)*z/(a-b*I),v=z},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Sin[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a-b*I),0]

(* integration.rubiExtension03_05CotLogExponentialWeightChartDR *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],zr=Exp[-2*I*c-2*I*d*x],w=a+b*Cot[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a+b*I)*z/(a-b*I),v=zr},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])+(2*I*d)*(e+f*x)^(m+2)/(f^2*(m+1)*(m+2))+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Sin[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a-b*I),0]

(* integration.rubiExtension03_05CotLogExponentialWeightChartRD *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],zr=Exp[-2*I*c-2*I*d*x],w=a+b*Cot[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a-b*I)*zr/(a+b*I),v=z},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])-(2*I*d)*(e+f*x)^(m+2)/(f^2*(m+1)*(m+2))+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Sin[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(a+b*I)*z/(a-b*I),0]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a-b*I),0]

(* integration.rubiExtension03_05CotLogExponentialWeightChartRR *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],zr=Exp[-2*I*c-2*I*d*x],w=a+b*Cot[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a-b*I)*zr/(a+b*I),v=zr},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Sin[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(a+b*I)*z/(a-b*I),0]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a-b*I),0]


(* integration.rubiExtension03_05TanhLogExponentialReflectedBase *)
Int[Log[a_+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*(-c)+2*(-d)*x],L=Log[a+b*Tanh[c+d*x]]},
    With[{u=-(a-b)*z/(a+b),v=-z},
      x*(L-Log[1-u]+Log[1-v])-(PolyLog[2,u]-PolyLog[2,v])/(2*(-d))]] /;
  FreeQ[{a,b,c,d},x] && LeQ[a-b,0] && NeQ[d*(a+b),0]

(* integration.rubiExtension03_05TanhLogExponentialReflectedWeight *)
Int[(e_.+f_.*x_)^m_.*Log[a_.+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*(-c)+2*(-d)*x],L=Log[a+b*Tanh[c+d*x]],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=-(a-b)*z/(a+b),v=-z},
      V*(L-Log[1-u]+Log[1-v])+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && LeQ[a-b,0] && NeQ[f*(a+b),0]

(* integration.rubiExtension03_05TanhLogExponentialBase *)
Int[Log[a_+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],w=a+b*Tanh[c+d*x]},
    With[{u=(-(a+b))*z/(a-b),v=-z},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])-PolyLog[2,u]/(2*d)+PolyLog[2,v]/(2*d),
        Unequal[Cosh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b),0]

(* integration.rubiExtension03_05TanhLogExponentialBaseChartDR *)
Int[Log[a_+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],zr=Exp[-2*c-2*d*x],w=a+b*Tanh[c+d*x]},
    With[{u=(-(a+b))*z/(a-b),v=-zr},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])+(2*d)*x^2/2-PolyLog[2,u]/(2*d)-PolyLog[2,v]/(2*d),
        Unequal[Cosh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b),0]

(* integration.rubiExtension03_05TanhLogExponentialBaseChartRD *)
Int[Log[a_+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],zr=Exp[-2*c-2*d*x],w=a+b*Tanh[c+d*x]},
    With[{u=(a-b)*zr/(-(a+b)),v=-z},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])-(2*d)*x^2/2+PolyLog[2,u]/(2*d)+PolyLog[2,v]/(2*d),
        Unequal[Cosh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(-(a+b))*z/(a-b),0]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b),0]

(* integration.rubiExtension03_05TanhLogExponentialBaseChartRR *)
Int[Log[a_+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],zr=Exp[-2*c-2*d*x],w=a+b*Tanh[c+d*x]},
    With[{u=(a-b)*zr/(-(a+b)),v=-zr},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])+PolyLog[2,u]/(2*d)-PolyLog[2,v]/(2*d),
        Unequal[Cosh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(-(a+b))*z/(a-b),0]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b),0]


(* integration.rubiExtension03_05TanhLogExponentialWeight *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],w=a+b*Tanh[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(-(a+b))*z/(a-b),v=-z},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Cosh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a-b),0]

(* integration.rubiExtension03_05TanhLogExponentialWeightChartDR *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],zr=Exp[-2*c-2*d*x],w=a+b*Tanh[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(-(a+b))*z/(a-b),v=-zr},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])+(2*d)*(e+f*x)^(m+2)/(f^2*(m+1)*(m+2))+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Cosh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a-b),0]

(* integration.rubiExtension03_05TanhLogExponentialWeightChartRD *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],zr=Exp[-2*c-2*d*x],w=a+b*Tanh[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a-b)*zr/(-(a+b)),v=-z},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])-(2*d)*(e+f*x)^(m+2)/(f^2*(m+1)*(m+2))+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Cosh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(-(a+b))*z/(a-b),0]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a-b),0]

(* integration.rubiExtension03_05TanhLogExponentialWeightChartRR *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],zr=Exp[-2*c-2*d*x],w=a+b*Tanh[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a-b)*zr/(-(a+b)),v=-zr},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Cosh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(-(a+b))*z/(a-b),0]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a-b),0]


(* integration.rubiExtension03_05CothLogMonomialNumerator *)
Int[Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{v=Exp[2*(-c)+2*(-d)*x],L=Log[a+b*Coth[c+d*x]]},
    With[{B=Log[(1-v)^2]/2},
      x*(L+B)-(PolyLog[2,1-v]+Log[v]*B)/(2*(-d))]] /;
  FreeQ[{a,b,c,d},x] && EqQ[a-b,0] && NeQ[d*(a+b),0]

(* integration.rubiExtension03_05CothLogComplementDenominator *)
Int[Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],L=Log[a+b*Coth[c+d*x]]},
    With[{u=(a+b)*z/(a-b),Bv=Log[(1-z)^2]/2},
      x*(L-Log[1-u]+Bv)-(PolyLog[2,u]+PolyLog[2,1-z]+Log[z]*Bv)/(2*d)]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b),0] && LeQ[(a+b)/(a-b),0]

(* integration.rubiExtension03_05CothLogComplementBoth *)
Int[Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],L=Log[a+b*Coth[c+d*x]]},
    With[{u=(a+b)*z/(a-b),Bv=Log[(1-z)^2]/2},
      With[{Bu=Log[(1-u)^2]/2},
        x*(L-Bu+Bv)+(PolyLog[2,1-u]+Log[u]*Bu-PolyLog[2,1-z]-Log[z]*Bv)/(2*d)]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b),0] && GtQ[(a+b)/(a-b),0]

(* integration.rubiExtension03_05CothLogExponentialBase *)
Int[Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],w=a+b*Coth[c+d*x]},
    With[{u=(a+b)*z/(a-b),v=z},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])-PolyLog[2,u]/(2*d)+PolyLog[2,v]/(2*d),
        Unequal[Sinh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b),0]

(* integration.rubiExtension03_05CothLogExponentialBaseChartDR *)
Int[Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],zr=Exp[-2*c-2*d*x],w=a+b*Coth[c+d*x]},
    With[{u=(a+b)*z/(a-b),v=zr},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])+(2*d)*x^2/2-PolyLog[2,u]/(2*d)-PolyLog[2,v]/(2*d),
        Unequal[Sinh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b),0]

(* integration.rubiExtension03_05CothLogExponentialBaseChartRD *)
Int[Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],zr=Exp[-2*c-2*d*x],w=a+b*Coth[c+d*x]},
    With[{u=(a-b)*zr/(a+b),v=z},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])-(2*d)*x^2/2+PolyLog[2,u]/(2*d)+PolyLog[2,v]/(2*d),
        Unequal[Sinh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(a+b)*z/(a-b),0]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b),0]

(* integration.rubiExtension03_05CothLogExponentialBaseChartRR *)
Int[Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],zr=Exp[-2*c-2*d*x],w=a+b*Coth[c+d*x]},
    With[{u=(a-b)*zr/(a+b),v=zr},
      ConditionalExpression[x*(Log[w]-Log[1-u]+Log[1-v])+PolyLog[2,u]/(2*d)-PolyLog[2,v]/(2*d),
        Unequal[Sinh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(a+b)*z/(a-b),0]]]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b),0]


(* integration.rubiExtension03_05CothLogExponentialWeight *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],w=a+b*Coth[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a+b)*z/(a-b),v=z},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Sinh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a-b),0]

(* integration.rubiExtension03_05CothLogExponentialWeightChartDR *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],zr=Exp[-2*c-2*d*x],w=a+b*Coth[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a+b)*z/(a-b),v=zr},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])+(2*d)*(e+f*x)^(m+2)/(f^2*(m+1)*(m+2))+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Sinh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a-b),0]

(* integration.rubiExtension03_05CothLogExponentialWeightChartRD *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],zr=Exp[-2*c-2*d*x],w=a+b*Coth[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a-b)*zr/(a+b),v=z},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])-(2*d)*(e+f*x)^(m+2)/(f^2*(m+1)*(m+2))+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Sinh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(a+b)*z/(a-b),0]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a-b),0]

(* integration.rubiExtension03_05CothLogExponentialWeightChartRR *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],zr=Exp[-2*c-2*d*x],w=a+b*Coth[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a-b)*zr/(a+b),v=zr},
      ConditionalExpression[V*(Log[w]-Log[1-u]+Log[1-v])+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x],
        Unequal[Sinh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
        Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi] && Unequal[(a+b)*z/(a-b),0]]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a-b),0]


(* integration.rubiExtension03_05TanLogMonomialBase *)
Int[Log[a_+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{v=-Exp[2*I*(-c)+2*I*(-d)*x],L=Log[a+b*Tan[c+d*x]]},
    x*(L+Log[1-v])+PolyLog[2,v]/(2*I*(-d))] /;
  FreeQ[{a,b,c,d},x] && EqQ[a+b*I,0] && NeQ[d*(a-b*I),0]

(* integration.rubiExtension03_05TanLogMonomialWeight *)
Int[(e_.+f_.*x_)^m_.*Log[a_.+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{v=-Exp[2*I*(-c)+2*I*(-d)*x],L=Log[a+b*Tan[c+d*x]],V=(e+f*x)^(m+1)/(f*(m+1))},
    V*(L+Log[1-v])-Int[(e+f*x)^m*Log[1-v],x]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && EqQ[a+b*I,0] && NeQ[f*(a-b*I),0]

(* integration.rubiExtension03_05CotLogMonomialBase *)
Int[Log[a_+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{v=Exp[2*I*(-c)+2*I*(-d)*x],L=Log[a+b*Cot[c+d*x]]},
    x*(L+Log[1-v])+PolyLog[2,v]/(2*I*(-d))] /;
  FreeQ[{a,b,c,d},x] && EqQ[a-b*I,0] && NeQ[d*(a+b*I),0]

(* integration.rubiExtension03_05CotLogMonomialWeight *)
Int[(e_.+f_.*x_)^m_.*Log[a_.+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{v=Exp[2*I*(-c)+2*I*(-d)*x],L=Log[a+b*Cot[c+d*x]],V=(e+f*x)^(m+1)/(f*(m+1))},
    V*(L+Log[1-v])-Int[(e+f*x)^m*Log[1-v],x]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && EqQ[a-b*I,0] && NeQ[f*(a+b*I),0]

(* integration.rubiExtension03_05TanLogExponentialMonomialBaseChartD *)
Int[Log[a_+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{v=-Exp[-2*I*c-2*I*d*x],w=a+b*Tan[c+d*x]},
    ConditionalExpression[x*(Log[w]+Log[1-v])-PolyLog[2,v]/(2*I*d),
      Unequal[Cos[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d},x] && EqQ[a+b*I,0] && NeQ[d,0]

(* integration.rubiExtension03_05TanLogExponentialMonomialBaseChartR *)
Int[Log[a_+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{v=-Exp[2*I*c+2*I*d*x],w=a+b*Tan[c+d*x]},
    ConditionalExpression[x*(Log[w]+Log[1-v])-(2*I*d)*x^2/2+PolyLog[2,v]/(2*I*d),
      Unequal[Cos[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d},x] && EqQ[a+b*I,0] && NeQ[d,0]

(* integration.rubiExtension03_05TanLogExponentialMonomialWeightChartD *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{v=-Exp[-2*I*c-2*I*d*x],w=a+b*Tan[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    ConditionalExpression[V*(Log[w]+Log[1-v])-Int[(e+f*x)^m*Log[1-v],x],
      Unequal[Cos[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d,e,f},x] && EqQ[a+b*I,0] && IGtQ[m,0] && NeQ[f,0]

(* integration.rubiExtension03_05TanLogExponentialMonomialWeightChartR *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{v=-Exp[2*I*c+2*I*d*x],w=a+b*Tan[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    ConditionalExpression[V*(Log[w]+Log[1-v])-(2*I*d)*(e+f*x)^(m+2)/(f^2*(m+1)*(m+2))-Int[(e+f*x)^m*Log[1-v],x],
      Unequal[Cos[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d,e,f},x] && EqQ[a+b*I,0] && IGtQ[m,0] && NeQ[f,0]

(* integration.rubiExtension03_05CotLogExponentialMonomialBaseChartD *)
Int[Log[a_+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{v=Exp[-2*I*c-2*I*d*x],w=a+b*Cot[c+d*x]},
    ConditionalExpression[x*(Log[w]+Log[1-v])-PolyLog[2,v]/(2*I*d),
      Unequal[Sin[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d},x] && EqQ[a-b*I,0] && NeQ[d,0]

(* integration.rubiExtension03_05CotLogExponentialMonomialBaseChartR *)
Int[Log[a_+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{v=Exp[2*I*c+2*I*d*x],w=a+b*Cot[c+d*x]},
    ConditionalExpression[x*(Log[w]+Log[1-v])-(2*I*d)*x^2/2+PolyLog[2,v]/(2*I*d),
      Unequal[Sin[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d},x] && EqQ[a-b*I,0] && NeQ[d,0]

(* integration.rubiExtension03_05CotLogExponentialMonomialWeightChartD *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{v=Exp[-2*I*c-2*I*d*x],w=a+b*Cot[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    ConditionalExpression[V*(Log[w]+Log[1-v])-Int[(e+f*x)^m*Log[1-v],x],
      Unequal[Sin[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d,e,f},x] && EqQ[a-b*I,0] && IGtQ[m,0] && NeQ[f,0]

(* integration.rubiExtension03_05CotLogExponentialMonomialWeightChartR *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{v=Exp[2*I*c+2*I*d*x],w=a+b*Cot[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    ConditionalExpression[V*(Log[w]+Log[1-v])-(2*I*d)*(e+f*x)^(m+2)/(f^2*(m+1)*(m+2))-Int[(e+f*x)^m*Log[1-v],x],
      Unequal[Sin[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d,e,f},x] && EqQ[a-b*I,0] && IGtQ[m,0] && NeQ[f,0]

(* integration.rubiExtension03_05TanhLogExponentialMonomialBaseChartD *)
Int[Log[a_+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{v=-Exp[-2*c-2*d*x],w=a+b*Tanh[c+d*x]},
    ConditionalExpression[x*(Log[w]+Log[1-v])-PolyLog[2,v]/(2*d),
      Unequal[Cosh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d},x] && EqQ[a-b,0] && NeQ[d,0]

(* integration.rubiExtension03_05TanhLogExponentialMonomialBaseChartR *)
Int[Log[a_+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{v=-Exp[2*c+2*d*x],w=a+b*Tanh[c+d*x]},
    ConditionalExpression[x*(Log[w]+Log[1-v])-(2*d)*x^2/2+PolyLog[2,v]/(2*d),
      Unequal[Cosh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d},x] && EqQ[a-b,0] && NeQ[d,0]

(* integration.rubiExtension03_05TanhLogExponentialMonomialWeightChartD *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{v=-Exp[-2*c-2*d*x],w=a+b*Tanh[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    ConditionalExpression[V*(Log[w]+Log[1-v])-Int[(e+f*x)^m*Log[1-v],x],
      Unequal[Cosh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d,e,f},x] && EqQ[a-b,0] && IGtQ[m,0] && NeQ[f,0]

(* integration.rubiExtension03_05TanhLogExponentialMonomialWeightChartR *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{v=-Exp[2*c+2*d*x],w=a+b*Tanh[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    ConditionalExpression[V*(Log[w]+Log[1-v])-(2*d)*(e+f*x)^(m+2)/(f^2*(m+1)*(m+2))-Int[(e+f*x)^m*Log[1-v],x],
      Unequal[Cosh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d,e,f},x] && EqQ[a-b,0] && IGtQ[m,0] && NeQ[f,0]

(* integration.rubiExtension03_05CothLogExponentialMonomialBaseChartD *)
Int[Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{v=Exp[-2*c-2*d*x],w=a+b*Coth[c+d*x]},
    ConditionalExpression[x*(Log[w]+Log[1-v])-PolyLog[2,v]/(2*d),
      Unequal[Sinh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d},x] && EqQ[a-b,0] && NeQ[d,0]

(* integration.rubiExtension03_05CothLogExponentialMonomialBaseChartR *)
Int[Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{v=Exp[2*c+2*d*x],w=a+b*Coth[c+d*x]},
    ConditionalExpression[x*(Log[w]+Log[1-v])-(2*d)*x^2/2+PolyLog[2,v]/(2*d),
      Unequal[Sinh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d},x] && EqQ[a-b,0] && NeQ[d,0]

(* integration.rubiExtension03_05CothLogExponentialMonomialWeightChartD *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{v=Exp[-2*c-2*d*x],w=a+b*Coth[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    ConditionalExpression[V*(Log[w]+Log[1-v])-Int[(e+f*x)^m*Log[1-v],x],
      Unequal[Sinh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d,e,f},x] && EqQ[a-b,0] && IGtQ[m,0] && NeQ[f,0]

(* integration.rubiExtension03_05CothLogExponentialMonomialWeightChartR *)
Int[(e_.+f_.*x_)^m_.*Log[a_+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{v=Exp[2*c+2*d*x],w=a+b*Coth[c+d*x],V=(e+f*x)^(m+1)/(f*(m+1))},
    ConditionalExpression[V*(Log[w]+Log[1-v])-(2*d)*(e+f*x)^(m+2)/(f^2*(m+1)*(m+2))-Int[(e+f*x)^m*Log[1-v],x],
      Unequal[Sinh[c+d*x],0] && Unequal[w,0] && Less[Abs[Arg[w]],Pi] &&
      Unequal[1-v,0] && Less[Abs[Arg[1-v]],Pi]]] /;
  FreeQ[{a,b,c,d,e,f},x] && EqQ[a-b,0] && IGtQ[m,0] && NeQ[f,0]

(* integration.rubiExtension03_05CothLogExponentialReflectedBase *)
Int[Log[a_.+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*(-c)+2*(-d)*x],L=Log[a+b*Coth[c+d*x]]},
    With[{u=(a-b)*z/(a+b),v=z},
      x*(L-Log[1-u]+Log[1-v])-(PolyLog[2,u]-PolyLog[2,v])/(2*(-d))]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a+b),0]

(* integration.rubiExtension03_05CothLogExponentialReflectedWeight *)
Int[(e_.+f_.*x_)^m_.*Log[a_.+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*(-c)+2*(-d)*x],L=Log[a+b*Coth[c+d*x]],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a-b)*z/(a+b),v=z},
      V*(L-Log[1-u]+Log[1-v])+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a+b),0]
