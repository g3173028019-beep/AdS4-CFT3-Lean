import AdS4CFT3.MABJMAxionMass
/-! Exact quadratic jets with a continuous divided third-order
remainder. Multiplication is an exact identity for the whole
function; this lets the actual seven-field potential retain all
mixed scalar directions without a large unverified Taylor series. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

structure QJet where
  v0 : ℝ
  v1 : ℝ
  v2 : ℝ
  rem : ℝ→ℝ
  cont : ContinuousAt rem 0

namespace QJet

def eval (j:QJet)(r:ℝ):ℝ:=j.v0+j.v1*r+j.v2*r^2+r^3*j.rem r

def constant (a:ℝ):QJet:=⟨a,0,0,fun _=>0,continuousAt_const⟩
def affine (a b:ℝ):QJet:=⟨a,b,0,fun _=>0,continuousAt_const⟩
def add (p q:QJet):QJet:=⟨p.v0+q.v0,p.v1+q.v1,p.v2+q.v2,fun r=>p.rem r+q.rem r,p.cont.add q.cont⟩
def neg (p:QJet):QJet:=⟨-p.v0,-p.v1,-p.v2,fun r=>-p.rem r,p.cont.neg⟩
def sub (p q:QJet):QJet:=add p (neg q)
def mul (p q:QJet):QJet:=
  ⟨p.v0*q.v0,p.v0*q.v1+p.v1*q.v0,p.v0*q.v2+p.v1*q.v1+p.v2*q.v0,
    fun r=>p.v1*q.v2+p.v2*q.v1+r*p.v2*q.v2+
      p.rem r*(q.v0+q.v1*r+q.v2*r^2)+q.rem r*(p.v0+p.v1*r+p.v2*r^2)+r^3*p.rem r*q.rem r,
    by have h:=p.cont;have h' :=q.cont;fun_prop⟩
def sq (p:QJet):QJet:=mul p p

@[simp] theorem eval_constant (a r:ℝ):(constant a).eval r=a:=by simp [constant,eval]
@[simp] theorem eval_affine (a b r:ℝ):(affine a b).eval r=a+b*r:=by simp [affine,eval]
@[simp] theorem eval_add (p q:QJet)(r:ℝ):(add p q).eval r=p.eval r+q.eval r:=by unfold add eval;ring
@[simp] theorem eval_neg (p:QJet)(r:ℝ):(neg p).eval r= -p.eval r:=by unfold neg eval;ring
@[simp] theorem eval_sub (p q:QJet)(r:ℝ):(sub p q).eval r=p.eval r-q.eval r:=by simp [sub];ring
@[simp] theorem eval_mul (p q:QJet)(r:ℝ):(mul p q).eval r=p.eval r*q.eval r:=by unfold mul eval;ring
@[simp] theorem eval_sq (p:QJet)(r:ℝ):(sq p).eval r=p.eval r^2:=by simp [sq,pow_two]

theorem first_zero_limit (p:QJet)(h:p.v1=0):
    Tendsto (fun r=>(p.eval r-p.v0)/r^2) (𝓝[≠] (0:ℝ)) (𝓝 p.v2):=by
  have h1: Tendsto (fun r:ℝ=>p.v2+r*p.rem r) (𝓝[≠] (0:ℝ)) (𝓝 p.v2):=by
    have c:ContinuousAt (fun r:ℝ=>p.v2+r*p.rem r) 0:=by have hh:=p.cont;fun_prop
    simpa using c.tendsto.mono_left (nhdsWithin_le_nhds (a:=0) (s:={0}ᶜ))
  apply h1.congr'
  filter_upwards [self_mem_nhdsWithin (a:=0) (s:={0}ᶜ)] with r hr
  have e:r≠0:=by simpa using hr
  unfold eval
  rw [h]
  field_simp [e]
  ring

theorem ratio_stationary (p q:QJet)(hq:q.v0≠0)
    (h:p.v1*q.v0-p.v0*q.v1=0):
    Tendsto (fun r=>(p.eval r/q.eval r-p.v0/q.v0)/r^2) (𝓝[≠] (0:ℝ))
      (𝓝 ((p.v2*q.v0-p.v0*q.v2)/q.v0^2)):=by
  let n:=sub (mul p (constant q.v0)) (mul q (constant p.v0))
  have n0:n.v0=0:=by unfold n sub mul add neg constant;ring
  have n1:n.v1=0:=by unfold n sub mul add neg constant;linarith
  have n2:n.v2=p.v2*q.v0-p.v0*q.v2:=by unfold n sub mul add neg constant;ring
  have l:=first_zero_limit n n1
  rw [n0,n2] at l
  have qcont:ContinuousAt q.eval 0:=by unfold eval;have h:=q.cont;fun_prop
  have qlim:Tendsto q.eval (𝓝[≠] (0:ℝ)) (𝓝 q.v0):=by simpa [eval] using qcont.tendsto.mono_left (nhdsWithin_le_nhds (a:=0) (s:={0}ᶜ))
  have dlim:Tendsto (fun r=>q.eval r*q.v0) (𝓝[≠] (0:ℝ)) (𝓝 (q.v0^2)):=by simpa [pow_two] using qlim.mul_const q.v0
  apply (l.div dlim (pow_ne_zero _ hq)).congr'
  filter_upwards [qlim.eventually_ne hq] with r hr
  simp [n]
  rw [div_sub_div _ _ hr hq]
  ring

#print axioms ratio_stationary
end QJet
end AdS4CFT3.MABJM
