import AdS4CFT3.TwistedIndex
import AdS4CFT3.MagneticHorizon
/-! # Magnetic I-extremization and the ABJM/STU entropy match
Criticality is a directional derivative statement for *all* charge-preserving
variations in the three-dimensional fugacity simplex, not just a variation
along a symmetric slice. The gravitational normalization is derived using
the previously proved flux/11d Newton reduction. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Charges AdS4CFT3.Gravity Filter
open scoped Topology
def scale (x:Charges)(p:ℝ):Charges:=⟨p*x.a,p*x.b,p*x.c,p*x.d⟩
def line (x v:Charges)(t:ℝ):Charges:=⟨x.a+t*v.a,x.b+t*v.b,x.c+t*v.c,x.d+t*v.d⟩
theorem prod_pos {x:Charges}(h:x.positive):0<x.prod:=by rcases h with ⟨ha,hb,hc,hd⟩;unfold prod;positivity
theorem scale_positive {x:Charges}(h:x.positive){p:ℝ}(hp:0<p):(scale x p).positive:=by
  rcases h with ⟨ha,hb,hc,hd⟩;exact ⟨mul_pos hp ha,mul_pos hp hb,mul_pos hp hc,mul_pos hp hd⟩
theorem scale_sum (x:Charges)(p:ℝ):(scale x p).sum=p*x.sum:=by unfold scale sum;ring
theorem weighted_attractor {x n:Charges}{r:ℝ}(H:x.positive)(hs:x.sum=1)(ha:Attractor r x n):
    weighted x n= -16*r^2:=by
  obtain ⟨A,B,C,D⟩:=ha
  obtain ⟨aa,bb,cc,dd⟩:=H
  unfold weighted;rw [A,B,C,D];unfold quadCharge;unfold sum at hs
  calc _ = 8*r^2*(2*(x.a+x.b+x.c+x.d)-4):=by field_simp [aa.ne',bb.ne',cc.ne',dd.ne'] <;>ring
       _ = _:=by rw [hs];ring
def trial (x n:Charges):ℝ:=Real.sqrt x.prod*weighted x n
theorem trial_scale {x:Charges}(hx:x.positive)(n:Charges){p:ℝ}(hp:0<p):
    trial (scale x p) n=p*trial x n:=by
  have h:(scale x p).prod=p^4*x.prod:=by unfold scale prod;ring
  have hw:weighted (scale x p) n=weighted x n/p:=by
    obtain ⟨ha,hb,hc,hd⟩:=hx
    unfold weighted scale;field_simp [hp.ne',ha.ne',hb.ne',hc.ne',hd.ne'] <;>ring
  unfold trial;rw [h,hw,Real.sqrt_mul (by positivity:0≤p^4),
    show p^4=(p^2)^2 by ring,Real.sqrt_sq (sq_nonneg p)]
  field_simp [hp.ne'] <;>ring
private theorem prodd (x v:Charges)(H:x.positive):
    HasDerivAt (fun t=> (line x v t).prod) (x.prod*weighted x v) 0:=by
  have hd (a b:ℝ):HasDerivAt (fun t:ℝ=>a+t*b) b 0:=by simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
  have hh:=(((hd x.a v.a).mul (hd x.b v.b)).mul (hd x.c v.c)).mul (hd x.d v.d)
  change HasDerivAt (fun t=>(line x v t).prod) _ 0 at hh
  convert hh using 1
  obtain ⟨a,b,c,d⟩:=H;unfold prod weighted;simp only [Pi.mul_apply,zero_mul,add_zero]
  field_simp [a.ne',b.ne',c.ne',d.ne'] <;>ring
def inverseMoment (x n v:Charges):ℝ:=n.a*v.a/x.a^2+n.b*v.b/x.b^2+n.c*v.c/x.c^2+n.d*v.d/x.d^2
private theorem weightd {x:Charges}(H:x.positive)(n v:Charges):
    HasDerivAt (fun t=>weighted (line x v t) n) (-inverseMoment x n v) 0:=by
  have hd (a b m:ℝ)(ha:0<a):HasDerivAt (fun t:ℝ=>m/(a+t*b)) (-m*b/a^2) 0:=by
    have hh:=((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
    have hh':HasDerivAt (fun t:ℝ=>a+t*b) b 0:=by simpa only [id_eq,one_mul] using hh
    have HH:=(hasDerivAt_const (0:ℝ) m).div hh' (by simpa using ha.ne')
    convert HH using 1 <;>simp only [Pi.div_def,id_eq,zero_mul,add_zero,zero_sub,neg_mul]
  obtain ⟨ha,hb,hc,hf⟩:=H
  have h:=(((hd x.a v.a n.a ha).add (hd x.b v.b n.b hb)).add (hd x.c v.c n.c hc)).add (hd x.d v.d n.d hf)
  change HasDerivAt (fun t=>weighted (line x v t) n) _ 0 at h
  convert h using 1;unfold inverseMoment;ring
theorem trial_derivative {x:Charges}(H:x.positive)(n v:Charges):
    HasDerivAt (fun t=>trial (line x v t) n)
      (Real.sqrt x.prod*((weighted x n)/2*(weighted x v)-inverseMoment x n v)) 0:=by
  have hz:line x v 0=x:=by cases x;simp [line]
  have hp:=prod_pos H
  have hd:=((prodd x v H).sqrt (by rw [hz];exact hp.ne')).mul (weightd H n v)
  change HasDerivAt (fun t=>trial (line x v t) n) _ 0 at hd
  convert hd using 1
  rw [hz];field_simp [(Real.sqrt_pos.mpr hp).ne']
  nlinarith only [congrArg (fun y:ℝ=>weighted x n*weighted x v*y) (Real.sq_sqrt hp.le)]
theorem horizon_critical {x n:Charges}{r:ℝ}(H:x.positive)(hs:x.sum=1)(hA:Attractor r x n)
    (v:Charges)(hv:v.sum=0):HasDerivAt (fun t=>trial (line x v t) n) 0 0:=by
  have hh:=trial_derivative H n v
  rw [weighted_attractor H hs hA] at hh
  have hc:inverseMoment x n v= -8*r^2*weighted x v:=by
    obtain ⟨aa,bb,cc,dd⟩:=H;obtain ⟨A,B,C,D⟩:=hA
    unfold inverseMoment weighted;rw [A,B,C,D];unfold quadCharge
    calc _ = 16*r^2*(v.a+v.b+v.c+v.d)-8*r^2*(v.a/x.a+v.b/x.b+v.c/x.c+v.d/x.d):=by
           field_simp [aa.ne',bb.ne',cc.ne',dd.ne'] <;>ring
         _ = _:=by change v.a+v.b+v.c+v.d=0 at hv;rw [hv];ring
  rwa [hc,show -(16:ℝ)*r^2/2*weighted x v- -8*r^2*weighted x v=0 by ring,mul_zero] at hh
theorem normalized_trial {x n:Charges}(hx:x.positive)(hs:x.sum=1)(hn:n.sum=2)(N:ℕ):
    leadingIndex (scale x (2*Real.pi)) n N=
      (-2*Real.pi*Real.sqrt 2/3*(N:ℝ)*Real.sqrt N)*trial x n:=by
  have hp:0<2*Real.pi:=by positivity
  rw [twisted_index (scale_positive hx hp) (by rw [scale_sum,hs,mul_one]) hn N,Real.sqrt_mul (by norm_num:(0:ℝ)≤2)]
  calc _ = (-(N:ℝ)*Real.sqrt N/3*Real.sqrt 2)*trial (scale x (2*Real.pi)) n:=by unfold trial;ring
       _ = _:=by rw [trial_scale hx n hp];ring
theorem twisted_horizon_match {β:Charges}(hβ:β.sum=0){rh R₇ ell:ℝ}(hr:0<rh)(hh:rh^2=rhSquared β)
    (hX:(sections β rh).positive)(hR:0<R₇)(he:0<ell)(N:ℕ)
    (hflux:(6/R₇)*(R₇^7*unitLensVolume 1)=(2*Real.pi*ell)^6*N):
    leadingIndex (scale (sections β rh) (2*Real.pi)) (magnetic β) N=
      entropy (reducedNewton ell R₇ 1) (R₇/2) rh (sections β rh) := by
  have hs:=section_one hβ hr.ne'
  rw [normalized_trial hX hs (magnetic_twist β),trial,weighted_attractor hX hs (magnetic_attractor β hr hh),horizon_entropy]
  have h:=m2_classical_coefficient (by omega:0<1) hR he hflux
  have h3:Real.sqrt (2*(1:ℝ)*(N:ℝ)^3)=Real.sqrt 2*(N:ℝ)*Real.sqrt N:=by
    rw [mul_one,Real.sqrt_mul (by norm_num:(0:ℝ)≤2),show (N:ℝ)^3=(N:ℝ)^2*(N:ℝ) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)];ring
  change Real.pi*(R₇/2)^2/(2*reducedNewton ell R₇ 1)=(Real.pi/3)*Real.sqrt (2*(1:ℝ)*(N:ℝ)^3) at h
  rw [h3] at h
  linear_combination (32*rh^2*Real.sqrt (sections β rh).prod)*(-h)
#print axioms horizon_critical
#print axioms twisted_horizon_match
end AdS4CFT3.Twisted
