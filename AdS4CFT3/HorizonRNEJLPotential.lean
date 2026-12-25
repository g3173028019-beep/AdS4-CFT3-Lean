import AdS4CFT3.HorizonRNSourceMap
/-! # Direct equality to the published longitudinal KI potential
This is not a comparison of UV coefficients alone. Edalati--Jottar--Leigh,
arXiv:1005.4075, equations (35),(36),(133), in r=1/u, have exactly the
Darboux-even Schrödinger potential used here. H=K+r³∂ᵣf, F=c/2 and
α±=c/4−a/r. We prove the polynomial certificate, not a fit to sample radii. -/
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
open Complex
namespace AdS4CFT3.Planar.Hor.RN.EJLPotential
def g(m a u:ℂ):=a*u-m
def j(m a u:ℂ):=4*a*u-3*m
def F(m a u:ℂ):=1+u^3*g m a u
def H(m a k u:ℂ):=k-u*j m a u
/-- Eq. (133) brace, before dividing by r²H². p=∂ᵣf. -/
def raw133(a k r f p:ℂ):=9*r^11*p^3+r^6*(3*(22*f-8)*r^4+9*k*r^2+4*a)*p^2+
 r^3*(216*r^6*f*(f-1)+8*k*r^4*(2*f-3)+k^2*r^2+8*a*k)*p+
 288*r^8*f*(f-1)^2-24*k*r^6*f*(f-1)+k^3*r^2+4*a*k^2
def poly(m a k u:ℂ):=
 -9*u^3*(j m a u)^3+(3*(22*F m a u-8)+9*k*u^2+4*a*u^4)*(j m a u)^2-
 (216*F m a u*g m a u+k^2*u+8*a*k*u^3)*j m a u-8*k*(-a+u^2*g m a u*(2*j m a u+3*g m a u))+
 288*F m a u*(g m a u)^2+k^3+4*a*k^2*u^2
theorem eq133(m a k:ℂ){u:ℂ}(hu:u≠0):u^2*raw133 a k (1/u) (F m a u) (-u^4*j m a u)=poly m a k u:=by
 unfold raw133 poly F g j;field_simp[hu];ring
/-- Eq. (36) divided by f, avoiding a coordinate division at f=0;
G is the Eq. (133) brace divided by r²H². γ with its branch sign is
4/(2c−3m), m=1+a. -/
def e36(m a k c u:ℂ):=4/(2*c-3*m)*((c/4-a*u)*
 (u^2*raw133 a k (1/u) (F m a u) (-u^4*j m a u)/(H m a k u)^2)+
 a/(c-4*a*u)*(k*H m a k u+8*a*F m a u)+2*a*u*(H m a k u-2*k)+
 a/(H m a k u)*(48*(1/u)^3*F m a u*(F m a u-1)+20*(1/u)^4*F m a u*(-u^4*j m a u)))
def num(m a k c u:ℂ):=(c-4*a*u)^2*poly m a k u+4*a*(k*H m a k u+8*a*F m a u)*(H m a k u)^2+
 8*a*u*(H m a k u-2*k)*(c-4*a*u)*(H m a k u)^2+4*a*(48*F m a u*g m a u-20*F m a u*j m a u)*(c-4*a*u)*H m a k u
lemma e36_num(m a k c:ℂ){u:ℂ}(hu:u≠0)(hh:H m a k u≠0)(hc:c-4*a*u≠0)(he:2*c-3*m≠0):
 e36 m a k c u=num m a k c u/((c-4*a*u)*(H m a k u)^2*(2*c-3*m)):=by
 unfold e36;rw[eq133 m a k hu];unfold num
 have e:F m a u-1=u^3*g m a u:=by unfold F;ring
 rw[e];field_simp [hu,hh,hc,he];ring
def cert(m a k c u:ℂ):=32*a^3*k^2*u^6 + 96*a^3*k*m*u^7 - 24*a^2*k^3*u^4 - 96*a^2*k^2*m*u^5 - 96*a^2*k^2*u^2 - 192*a^2*k*m^2*u^6 - 96*a^2*k*m*u^3 + 20*a*k^3*m*u^3 - 8*a*k^3 + 72*a*k^2*m^2*u^4 + 108*a*k*m^3*u^5 + c^2*(32*a^3*u^8 - 8*a^2*k*u^6 - 56*a^2*m*u^7 + 32*a^2*u^4 + 4*a*k^2*u^4 + 8*a*k*m*u^5 + 40*a*k*u^2 + 30*a*m^2*u^6 + 24*a*m*u^3 + k^3*u^2 + k^2*m*u^3 - 4*k^2 - 3*k*m^2*u^4 - 24*k*m*u - 9*m^3*u^5 - 18*m^2*u^2) + c*(-32*a^2*k^2*u^5 - 40*a^2*k*m*u^6 - 128*a^2*k*u^3 - 24*a^2*m^2*u^7 - 192*a^2*m*u^4 + 8*a*k^3*u^3 + 46*a*k^2*m*u^4 + 32*a*k^2*u + 72*a*k*m^2*u^5 + 72*a*k*m*u^2 + 36*a*m^3*u^6 + 72*a*m^2*u^3 - 9*k^3*m*u^2 - 30*k^2*m^2*u^3 - 6*k^2*m - 27*k*m^3*u^4) - k^5 - 6*k^4*m*u - 9*k^3*m^2*u^2
lemma certificate(m a k c u:ℂ):
 num m a k c u*(k+c*u)^2-
 (2*c^2*F m a u+(k^2-c*u^2*j m a u)*(k+c*u))*(c-4*a*u)*(H m a k u)^2*(2*c-3*m)=
 cert m a k c u*(c^2-3*m*c-4*a*k):=by simp only [cert,num,poly,F,g,j,H];ring
def plusV(a k c b u:ℂ):=2*c^2*RN.f a u/(d k c u)^2+c*(2*b-RN.fp a u)/(d k c u)
theorem matching{a k c b u:ℂ}(sc:Sector a k c b)(hu:u≠0)(hh:H (1+a) a k u≠0)(hc:c-4*a*u≠0)
 (he:2*c-3*(1+a)≠0)(hd:d k c u≠0):
 e36 (1+a) a k c u=plusV a k c b u:=by
 have ce:=certificate (1+a) a k c u
 have root:c^2-3*(1+a)*c-4*a*k=0:=by linear_combination sc.1
 rw[root,mul_zero,sub_eq_zero] at ce
 have f:RN.f a u=F (1+a) a u:=by unfold RN.f F g;ring
 have fp:RN.fp a u=u^2*j (1+a) a u:=by unfold RN.fp j;ring
 have b':c*(2*b-RN.fp a u)=k^2-c*u^2*j (1+a) a u:=by rw[fp];linear_combination (norm:=ring) sc.2
 have den:(c-4*a*u)*(H (1+a) a k u)^2*(2*c-3*(1+a))≠0:=mul_ne_zero (mul_ne_zero hc (pow_ne_zero 2 hh)) he
 have h:d k c u=k+c*u:=rfl;rw[h] at hd
 calc e36 (1+a) a k c u=(2*c^2*F (1+a) a u+(k^2-c*u^2*j (1+a) a u)*(k+c*u))/(k+c*u)^2:=by
        rw[e36_num _ _ _ _ hu hh hc he];apply (div_eq_div_iff den (pow_ne_zero 2 hd)).mpr;linear_combination (norm:=ring) ce
      _=_:=by unfold plusV;rw[f,b',h];field_simp[hd] <;> ring
end AdS4CFT3.Planar.Hor.RN.EJLPotential
