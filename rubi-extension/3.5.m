(* Extends 3.5 Miscellaneous logarithms.m; these rules are not part of released Rubi.
   Try these exponential charts after released exact forms and before
   generic logarithm parts. *)

(* integration.rubiExtension03_05TanLogExponentialBase *)
Int[Log[a_+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],L=Log[a+b*Tan[c+d*x]]},
    With[{u=-(a-b*I)*z/(a+b*I),v=-z},
      x*(L-Log[1-u]+Log[1-v])-(PolyLog[2,u]-PolyLog[2,v])/(2*I*d)]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a+b*I),0]

(* integration.rubiExtension03_05TanLogExponentialWeight *)
Int[(e_.+f_.*x_)^m_.*Log[a_.+b_.*Tan[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],L=Log[a+b*Tan[c+d*x]],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=-(a-b*I)*z/(a+b*I),v=-z},
      V*(L-Log[1-u]+Log[1-v])+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x]]] /;
  FreeQ[{a,b,c,d,e,f},x] && IGtQ[m,0] && NeQ[f*(a+b*I),0]

(* integration.rubiExtension03_05CotLogExponentialBase *)
Int[Log[a_+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],L=Log[a+b*Cot[c+d*x]]},
    With[{u=(a+b*I)*z/(a-b*I),v=z},
      x*(L-Log[1-u]+Log[1-v])-(PolyLog[2,u]-PolyLog[2,v])/(2*I*d)]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b*I),0]

(* integration.rubiExtension03_05CotLogExponentialWeight *)
Int[(e_.+f_.*x_)^m_.*Log[a_.+b_.*Cot[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*I*c+2*I*d*x],L=Log[a+b*Cot[c+d*x]],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a+b*I)*z/(a-b*I),v=z},
      V*(L-Log[1-u]+Log[1-v])+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x]]] /;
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
  With[{z=Exp[2*c+2*d*x],L=Log[a+b*Tanh[c+d*x]]},
    With[{u=-(a+b)*z/(a-b),v=-z},
      x*(L-Log[1-u]+Log[1-v])-(PolyLog[2,u]-PolyLog[2,v])/(2*d)]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b),0]

(* integration.rubiExtension03_05TanhLogExponentialWeight *)
Int[(e_.+f_.*x_)^m_.*Log[a_.+b_.*Tanh[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],L=Log[a+b*Tanh[c+d*x]],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=-(a+b)*z/(a-b),v=-z},
      V*(L-Log[1-u]+Log[1-v])+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x]]] /;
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
  With[{z=Exp[2*c+2*d*x],L=Log[a+b*Coth[c+d*x]]},
    With[{u=(a+b)*z/(a-b),v=z},
      x*(L-Log[1-u]+Log[1-v])-(PolyLog[2,u]-PolyLog[2,v])/(2*d)]] /;
  FreeQ[{a,b,c,d},x] && NeQ[d*(a-b),0]

(* integration.rubiExtension03_05CothLogExponentialWeight *)
Int[(e_.+f_.*x_)^m_.*Log[a_.+b_.*Coth[c_.+d_.*x_]],x_Symbol] :=
  With[{z=Exp[2*c+2*d*x],L=Log[a+b*Coth[c+d*x]],V=(e+f*x)^(m+1)/(f*(m+1))},
    With[{u=(a+b)*z/(a-b),v=z},
      V*(L-Log[1-u]+Log[1-v])+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x]]] /;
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
