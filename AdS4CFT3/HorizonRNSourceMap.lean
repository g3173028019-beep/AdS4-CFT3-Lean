import AdS4CFT3.HorizonChargedChannels
/-! # Physical charged sound source is Robin, not Dirichlet
Edalati--Jottar--Leigh, arXiv:1005.4075, (50),(54), are the named linear
asymptotic Einstein--Maxwell dictionary used here. Reciprocal radius u=1/r,
K=Q² q², c±=2F±, a=Q², ν=Q²/μ. The retarded EF even field is w, whereas
the Schwarzschild KI field is exp(-s τ) w/(K+cu). The two physical source
and response matrices and their exceptional loci are kept explicit. -/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hor.RN.UV
def KI (K c s:ℂ)(T w:ℂ→ℂ)(u:ℂ):=Complex.exp (-s*T u)*w u/(K+c*u)
def source (s A B:ℂ):=B-s*A
theorem physical_robin {K c s A B:ℂ}{T w:ℂ→ℂ}
 (hk:K≠0)(hT:T 0=0)(hd:HasDerivAt T 1 0)(ha:w 0=A)(hb:HasDerivAt w B 0) :
 KI K c s T w 0=A/K ∧
 HasDerivAt (KI K c s T w) ((B-s*A)/K-c*A/K^2) 0 ∧
 (c/K)*KI K c s T w 0 + deriv (KI K c s T w) 0=source s A B/K:=by
 have e:KI K c s T w 0=A/K:=by simp [KI,hT,ha]
 have H:HasDerivAt (KI K c s T w) ((B-s*A)/K-c*A/K^2) 0:=by
  apply ((((hd.const_mul (-s)).cexp.fun_mul hb).fun_div (RN.dd K c 0) (by simpa [RN.d] using hk))).congr_deriv
  simp [RN.d,hT,ha];field_simp;ring
 refine ⟨e,H,?_⟩;rw[e,H.deriv];unfold source;field_simp;ring

def src(c ν h j:ℂ):= -(c*h/8)-ν*j
def resp (c ν K p j:ℂ):= -(3/4:ℂ)*c*p-ν*K*j
def localTerm (a K c hy ht:ℂ):=c^2/4*hy-a*K/2*ht
/-- Two standard UV expansion identities; not axioms about a quantum theory. -/
structure EJL (a K c ν h z p j hy ht A B s R:ℂ) : Prop where
 leading : R*A=resp c ν K p j+localTerm a K c hy ht
 robin : R*source s A B=K*src c ν h z
theorem selected_response {a K c ν h z p j hy ht A B s R:ℂ}
 (m:EJL a K c ν h z p j hy ht A B s R)(hs:source s A B≠0):
 resp c ν K p j+localTerm a K c hy ht = (A/source s A B)*(K*src c ν h z):=by
 rw[←m.leading,←m.robin];field_simp
/-- Source rows are independent precisely off c₁=c₂ (and ν=0); the
subtracted response rows likewise require nonzero momentum. -/
theorem response_determinants(c e ν K:ℂ):
 (-c/8)*(-ν)-(-e/8)*(-ν)=ν*(c-e)/8 ∧
 (-(3/4:ℂ)*c)*(-ν*K)-(-(3/4:ℂ)*e)*(-ν*K)=3*ν*K*(c-e)/4:=by
 constructor <;> ring
theorem pure_metric {a K c e ν h p j ht A B U V s R J:ℂ}
 (m:EJL a K c ν h 0 p j 0 ht A B s R)
 (n:EJL a K e ν h 0 p j 0 ht U V s J)
 (he:c≠e)(hS:source s A B≠0)(hT:source s U V≠0):
 p=K*h/(6*(c-e))*(c*(A/source s A B)-e*(U/source s U V)):=by
 have l:=selected_response m hS;have r:=selected_response n hT
 unfold resp localTerm src at l r
 have diff:(6*(c-e))*p=K*h*(c*(A/source s A B)-e*(U/source s U V)):=by
  linear_combination (norm:=ring) -8*l+8*r
 calc p=((6*(c-e))*p)/(6*(c-e)):=by field_simp [sub_ne_zero.mpr he]
      _=_:=by rw[diff];ring
theorem select_source{c e ν:ℂ}(hn:ν≠0)(h:ℂ):
 src e ν h (-e*h/(8*ν))=0 ∧ src c ν h (-e*h/(8*ν))= -(c-e)*h/8:=by
 unfold src;constructor <;> field_simp <;> ring
end AdS4CFT3.Planar.Hor.RN.UV
