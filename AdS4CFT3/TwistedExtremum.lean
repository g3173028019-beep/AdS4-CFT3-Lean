import AdS4CFT3.MagneticMatching
/-! # Recovering the magnetic attractor from boundary I-extremization
Rather than postulating the bulk charges to verify criticality, solve the
field-theory stationarity equations on the three-dimensional simplex and
recover the quadratic STU charge map. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Charges Filter
open scoped Topology
def Grad (x n:Charges):Charges:=
  let S:=weighted x n
  ⟨S/(2*x.a)-n.a/x.a^2,S/(2*x.b)-n.b/x.b^2,S/(2*x.c)-n.c/x.c^2,S/(2*x.d)-n.d/x.d^2⟩
def dot4 (a b:Charges):ℝ:=a.a*b.a+a.b*b.b+a.c*b.c+a.d*b.d
def Stationary (x n:Charges):Prop:=∀v:Charges,v.sum=0 → HasDerivAt (fun t=>trial (line x v t) n) 0 0
theorem grad_d (x n:Charges)(H:x.positive)(v:Charges):
    HasDerivAt (fun t=>trial (line x v t) n) (Real.sqrt x.prod*dot4 (Grad x n) v) 0:=by
  convert trial_derivative H n v using 1
  obtain ⟨ha,hb,hc,hd⟩:=H
  let S:=weighted x n
  change Real.sqrt x.prod*( (S/(2*x.a)-n.a/x.a^2)*v.a+(S/(2*x.b)-n.b/x.b^2)*v.b+
    (S/(2*x.c)-n.c/x.c^2)*v.c+(S/(2*x.d)-n.d/x.d^2)*v.d)=_
  change _=Real.sqrt x.prod*(S/2*(v.a/x.a+v.b/x.b+v.c/x.c+v.d/x.d)-
    (n.a*v.a/x.a^2+n.b*v.b/x.b^2+n.c*v.c/x.c^2+n.d*v.d/x.d^2))
  field_simp [ha.ne',hb.ne',hc.ne',hd.ne'] <;>ring
theorem grad_pair_radial {x:Charges}(H:x.positive)(n:Charges):
    dot4 (Grad x n) x=weighted x n:=by
  obtain ⟨ha,hb,hc,hd⟩:=H
  unfold dot4 Grad weighted;field_simp [ha.ne',hb.ne',hc.ne',hd.ne'] <;>ring
theorem boundary_flux_law {x n:Charges}(H:x.positive)(hs:x.sum=1)(stat:Stationary x n):
    let s:= -(weighted x n)/2
    n.a=s*x.a*(2*x.a-1) ∧ n.b=s*x.b*(2*x.b-1) ∧
    n.c=s*x.c*(2*x.c-1) ∧ n.d=s*x.d*(2*x.d-1) := by
  have hz (v:Charges)(hv:v.sum=0):dot4 (Grad x n) v=0:=by
    have hh:=(grad_d x n H v).unique (stat v hv)
    exact (mul_eq_zero.mp hh).resolve_left (Real.sqrt_pos.mpr (prod_pos H)).ne'
  have A:=hz ⟨1,0,0,-1⟩ (by norm_num [sum]);have B:=hz ⟨0,1,0,-1⟩ (by norm_num [sum])
  have C:=hz ⟨0,0,1,-1⟩ (by norm_num [sum])
  simp only [dot4,mul_one,mul_zero,zero_add,add_zero,mul_neg,←sub_eq_add_neg,sub_eq_zero] at A B C
  have HH:=grad_pair_radial H n
  unfold dot4 at HH;rw [A,B,C] at HH
  have hK:(Grad x n).d=weighted x n:=by
    calc _=(Grad x n).d*x.sum:=by rw [hs,mul_one]
         _=_:=by unfold sum;linear_combination HH
  rw [hK] at A B C
  have eqn(q p:ℝ)(hp:0<p)(h:(weighted x n)/(2*p)-q/p^2=weighted x n):
      q= -(weighted x n)/2*p*(2*p-1):=by
    field_simp [hp.ne'] at h
    linarith
  exact ⟨eqn _ _ H.1 A,eqn _ _ H.2.1 B,eqn _ _ H.2.2.1 C,eqn _ _ H.2.2.2 hK⟩
theorem from_boundary_attractor {x n:Charges}(H:x.positive)(hs:x.sum=1)(stat:Stationary x n)
    (na:n.a<0)(nb:n.b<0):
    ∃r:ℝ,0<r ∧ Attractor r x n:=by
  obtain ⟨A,B,C,D⟩:=boundary_flux_law H hs stat
  let s:= -weighted x n/2
  have sp:0<s:=by
    by_contra! h
    have hsmall:x.a≤1/2 ∨ x.b≤1/2:=by
      obtain ⟨ha,hb,hc,hd⟩:=H;unfold sum at hs;by_contra! hh
      linarith [hh.1,hh.2]
    rcases hsmall with hA|hB
    · have nn:0≤s*x.a*(2*x.a-1):=mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h H.1.le) (by linarith)
      change n.a=s*x.a*(2*x.a-1) at A;linarith
    · have nn:0≤s*x.b*(2*x.b-1):=mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h H.2.1.le) (by linarith)
      change n.b=s*x.b*(2*x.b-1) at B;linarith
  refine ⟨Real.sqrt (s/8),Real.sqrt_pos.mpr (by positivity),?_⟩
  unfold Attractor quadCharge
  rw [Real.sq_sqrt (by positivity)]
  have h8:8*(s/8)=s:=by ring
  rw [h8];exact ⟨A,B,C,D⟩
theorem line_normalized (x v:Charges)(t:ℝ):(line x v t).sum=x.sum+t*v.sum:=by unfold line sum;ring
theorem leading_critical {x n:Charges}(H:x.positive)(hs:x.sum=1)(hn:n.sum=2)(hS:Stationary x n)
    (N:ℕ)(v:Charges)(hv:v.sum=0):
    HasDerivAt (fun t=>leadingIndex (scale (line x v t) (2*Real.pi)) n N) 0 0:=by
  have hpos (a b:ℝ)(ha:0<a):∀ᶠ t:ℝ in 𝓝 0,0<a+t*b:=by
    have hh:ContinuousAt (fun t:ℝ=>a+t*b) 0:=by fun_prop
    exact hh.eventually (lt_mem_nhds (by simpa using ha))
  have hE:∀ᶠ t:ℝ in 𝓝 0,(line x v t).positive:=by
    filter_upwards [hpos _ v.a H.1,hpos _ v.b H.2.1,hpos _ v.c H.2.2.1,hpos _ v.d H.2.2.2] with t ha hb hc hd
    exact ⟨ha,hb,hc,hd⟩
  have h:= (hS v hv).const_mul (-2*Real.pi*Real.sqrt 2/3*(N:ℝ)*Real.sqrt N)
  rw [mul_zero] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hE] with t ht
  exact normalized_trial ht (by rw [line_normalized,hs,hv,mul_zero,add_zero]) hn N
#print axioms boundary_flux_law
#print axioms from_boundary_attractor
#print axioms leading_critical
end AdS4CFT3.Twisted
