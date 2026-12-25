import AdS4CFT3.MellinWard
import AdS4CFT3.MellinGrid
/-! # General crossing-symmetric two-derivative tree ansatz
Three independent exchange couplings and four contact parameters. External
Mellin amplitude is divided by π, the scalar master by the same π. -/
namespace AdS4CFT3.MellinWardAnsatz
open MellinWard MellinSpin MellinTree MellinGrid MellinScalarTower
noncomputable section
structure Par (K:Type*) where
  sc:K
  vc:K
  gc:K
  a:K
  b:K
  c:K
  d:K
variable {K:Type*} [Field K]
def phys (l:K):Par K:=⟨l,-4*l,l/3,0,8*l,-l/2,-2*l⟩
def vbar (f:K→K) (s w:K):=w*(f s+1/2)/s
def gbar (f:K→K) (s w:K):=3*((s*(s+2)-4*s*s+2*s^2+2*w^2)/(s*(s+2))*f s+
  (s^2+w^2)/s/2-(s^2+4*s+w^2)/(s+2)/4)
def localTerm (q:Par K) (f:K→K) (s t u x y z:K):=
  q.sc*(4*x*y+4*x*z-x^2)*f s+q.vc*x*(y-z)*vbar f s (t-u)+q.gc*x^2*gbar f s (t-u)
def polyTerm (q:Par K) (s t u x y z:K):=
  q.a*(x^2+y^2+z^2)+q.b*(x*y+x*z+y*z)+q.c*(s*x^2+u*y^2+t*z^2)+q.d*(t*x*y+u*x*z+s*y*z)
def shape (q:Par K) (f:K→K) (s t:K):Quad K:=
  let u:=4-s-t
  let S:=f s;let T:=f t;let U:=f u
  let Vs:=vbar f s (t-u);let Vt:=vbar f t (s-u);let Vu:=vbar f u (t-s)
  ⟨-q.sc*S+q.gc*gbar f s (t-u)+q.a+q.c*s,
   4*q.sc*(S+U)+q.vc*(Vs+Vu)+q.b+q.d*t,
   4*q.sc*(S+T)-q.vc*(Vs+Vt)+q.b+q.d*u,
   -q.sc*U+q.gc*gbar f u (t-s)+q.a+q.c*u,
   4*q.sc*(T+U)+q.vc*(Vt-Vu)+q.b+q.d*s,
   -q.sc*T+q.gc*gbar f t (s-u)+q.a+q.c*t⟩

theorem expand (q:Par K) (f:K→K) (s t u x y z:K) (h:s+t+u=4):
    eval (shape q f s t) x y z=localTerm q f s t u x y z+localTerm q f t s u z y x+
      localTerm q f u t s y x z+polyTerm q s t u x y z:=by
  have hu:4-s-t=u:=by linear_combination -h
  unfold shape eval localTerm polyTerm;rw [hu];ring

theorem spin {s:ℂ} (hs:s≠0) (hs':s+2≠0) (hr:Regular s) (w:ℂ) :
    (Real.pi:ℂ)*vbar fn s w=V s w ∧ (Real.pi:ℂ)*gbar fn s w=G s w :=by
  have hp:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  rw [vector_closed hs hr,grav_closed hs hs' hr];unfold vbar gbar A B C MellinWeights.N fn
  constructor <;>field_simp [hs,hs',hp] <;>ring

theorem physical_local {s:ℂ} (hs:s≠0) (hs':s+2≠0) (hr:Regular s) (l t u x y z:ℂ) :
    (Real.pi:ℂ)*localTerm (phys l) fn s t u x y z=exchange l s t u x y z :=by
  have hp:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have hF:(Real.pi:ℂ)*fn s=F s:=by unfold fn;field_simp
  have hv:=spin hs hs' hr (t-u)
  simp only [localTerm,phys,exchange,scalarColor,vectorColor]
  rw [←hv.1,←hv.2,←hF];ring
theorem physical_contact (l s t u x y z:ℂ) (h:s+t+u=4) :
    (Real.pi:ℂ)*polyTerm (phys l) s t u x y z=contact l s t u x y z :=by
  have hu:u=4-s-t:=by linear_combination h
  rw [hu];unfold polyTerm phys contact;ring

theorem actual {s t u:ℂ} (h:s+t+u=4) (hs:s≠0) (hs':s+2≠0) (rs:Regular s) (ht:t≠0)
    (ht':t+2≠0) (rt:Regular t) (hu:u≠0) (hu':u+2≠0) (ru:Regular u) (l x y z:ℂ) :
    (Real.pi:ℂ)*eval (shape (phys l) fn s t) x y z=amplitude l s t u x y z :=by
  rw [expand _ _ s t u x y z h, mul_add,mul_add,mul_add,physical_local hs hs' rs,
    physical_local ht ht' rt,physical_local hu hu' ru,physical_contact _ _ _ _ _ _ _ h,amplitude]
#print axioms actual
end
end AdS4CFT3.MellinWardAnsatz
