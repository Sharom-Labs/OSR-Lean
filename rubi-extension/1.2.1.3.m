(* Extends 1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m.
   These rules are not part of released Rubi. They stand after the last productive rule
   and before Unintegrable.

   The released rules take one half-integer order of the linear factor and of the quadratic at a time
   beside a pole of order 1. These rules take a pole of any order apart until they apply. *)

(* Two linear factors, one with a pole and one with a half-integer order below -1. *)
(* integration.rubiExtension01_02_01_03SplitLinearPoles *)
Int[(d_.+e_.*x_)^m_*(f_.+g_.*x_)^n_*(a_.+b_.*x_+c_.*x_^2)^p_,x_Symbol] :=
  Dist[1/(e*f-d*g),
    Dist[e,Int[(d+e*x)^m*(f+g*x)^(n+1)*(a+b*x+c*x^2)^p,x],x] -
    Dist[g,Int[(d+e*x)^(m+1)*(f+g*x)^n*(a+b*x+c*x^2)^p,x],x],x] /;
  FreeQ[{a,b,c,d,e,f,g,m,n,p},x] && NeQ[e*f-d*g,0] && ILtQ[m,0] && IntegerQ[n+1/2] && LtQ[n,-1] && IntegerQ[p+1/2]

(* integration.rubiExtension01_02_01_03SplitLinearPolesPure *)
Int[(d_.+e_.*x_)^m_*(f_.+g_.*x_)^n_*(a_+c_.*x_^2)^p_,x_Symbol] :=
  Dist[1/(e*f-d*g),
    Dist[e,Int[(d+e*x)^m*(f+g*x)^(n+1)*(a+c*x^2)^p,x],x] -
    Dist[g,Int[(d+e*x)^(m+1)*(f+g*x)^n*(a+c*x^2)^p,x],x],x] /;
  FreeQ[{a,c,d,e,f,g,m,n,p},x] && NeQ[e*f-d*g,0] && ILtQ[m,0] && IntegerQ[n+1/2] && LtQ[n,-1] && IntegerQ[p+1/2]

(* A pole of a linear factor beside a quadratic of half-integer order below -1. *)
(* integration.rubiExtension01_02_01_03SplitQuadraticFromPole *)
Int[(d_.+e_.*x_)^m_*(f_.+g_.*x_)^n_*(a_.+b_.*x_+c_.*x_^2)^p_,x_Symbol] :=
  Dist[1/(c*d^2-b*d*e+a*e^2),
    Dist[e^2,Int[(d+e*x)^m*(f+g*x)^n*(a+b*x+c*x^2)^(p+1),x],x] -
    Dist[b*e-2*c*d,Int[(d+e*x)^(m+1)*(f+g*x)^n*(a+b*x+c*x^2)^p,x],x] -
    Dist[c,Int[(d+e*x)^(m+2)*(f+g*x)^n*(a+b*x+c*x^2)^p,x],x],x] /;
  FreeQ[{a,b,c,d,e,f,g,m,n,p},x] && NeQ[c*d^2-b*d*e+a*e^2,0] && ILtQ[m,0] && IntegerQ[n+1/2] && IntegerQ[p+1/2] && LtQ[p,-1]

(* integration.rubiExtension01_02_01_03SplitQuadraticFromPolePure *)
Int[(d_.+e_.*x_)^m_*(f_.+g_.*x_)^n_*(a_+c_.*x_^2)^p_,x_Symbol] :=
  Dist[1/(c*d^2+a*e^2),
    Dist[e^2,Int[(d+e*x)^m*(f+g*x)^n*(a+c*x^2)^(p+1),x],x] +
    Dist[2*c*d,Int[(d+e*x)^(m+1)*(f+g*x)^n*(a+c*x^2)^p,x],x] -
    Dist[c,Int[(d+e*x)^(m+2)*(f+g*x)^n*(a+c*x^2)^p,x],x],x] /;
  FreeQ[{a,c,d,e,f,g,m,n,p},x] && NeQ[c*d^2+a*e^2,0] && ILtQ[m,0] && IntegerQ[n+1/2] && IntegerQ[p+1/2] && LtQ[p,-1]
