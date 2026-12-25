import AdS4CFT3.MellinD6MixedAmbiguity
/-! # Existence with the correct protected degree-seven 2244 flat symbol

This is one reference solution of the full mixed Ward equations, not a
proposal for the physically selected finite-radius correlator. It is
chosen to vanish exactly at s=4, so the two independent curvature shapes
can be added to realize arbitrary low-spin data without changing its
prescribed nonzero 11D protected flat-space tensor. -/
namespace AdS4CFT3.MellinD6MixedReference
open MellinWard MellinR4Vertex MellinD6MixedWard MellinD6MixedCurvature MellinD6MixedSupport
noncomputable section
def a (e s r:ℂ):= -(r-s)*(r+s)*(6435*r^4 - 12870*r^2*s^2 - 349206*r^2*s*e - 
  9279600*r^2*e^2 + 6435*s^4 + 349206*s^3*e + 10467600*s^2*e^2 + 
  34650240*s*e^3 + 31260544*e^4)/411840
def b (e s r:ℂ):=(r-s)*(6435*r^4*s + 30030*r^4*e - 133848*r^3*s*e - 
  115632*r^3*e^2 - 12870*r^2*s^3 - 275418*r^2*s^2*e - 9556008*r^2*s*e^2 - 
  25056600*r^2*e^3 + 133848*r*s^3*e + 4887960*r*s^2*e^2 + 130147392*r*s*e^3 - 
  48301856*r*e^4 + 6435*s^5 + 245388*s^4*e + 5971680*s^3*e^2 - 
  77303592*s^2*e^3 - 64511712*s*e^4 + 199727616*e^5)/102960
def c (e s r:ℂ):= -(r-s)*(s-6*e)*(6435*r^3*s - 17160*r^3*e - 6435*r^2*s^2 - 
  18876*r^2*s*e + 98208*r^2*e^2 - 6435*r*s^3 - 259974*r*s^2*e - 
  7880004*r*s*e^2 + 21967248*r*e^3 + 6435*s^4 + 296010*s^3*e + 
  8375796*s^2*e^2 - 7941168*s*e^3 - 41920000*e^4)/102960
def d (e s r:ℂ):=(s-6*e)*(6435*r^4*s - 17160*r^4*e - 12870*r^2*s^3 - 
  47190*r^2*s^2*e - 8845716*r^2*s*e^2 + 23086608*r^2*e^3 + 6435*s^5 + 
  64350*s^4*e + 489060*s^3*e^2 - 196337904*s^2*e^3 + 1029339392*s*e^4 - 
  1262059520*e^5)/51480
def inside (e s r:ℂ):Quad ℂ:=⟨a e s r,b e s r,b e s (-r),c e s r,d e s r,c e s (-r)⟩
def pack (e s r:ℂ):Quad ℂ:=times (s-4*e) (inside e s r)
def seven (e s t:ℂ):Quad ℂ:=pack e s (2*t+s-6*e)
theorem crossing (e s t:ℂ):seven e s (6*e-s-t)=swap (seven e s t):=by
  have A (r:ℂ):a e s (-r)=a e s r:=by unfold a;ring
  have B (r:ℂ):d e s (-r)=d e s r:=by unfold d;ring
  simp only [seven,show 2*(6*e-s-t)+s-6*e= -(2*t+s-6*e) by ring,pack,inside,swap,times,neg_neg,A,B]
theorem flat (s t x y z:ℂ):eval (seven 0 s t) x y z=
    (s*t*(-s-t))*(t*(-s-t)*x+s*t*y+s*(-s-t)*z)^2:=by
  simp only [seven,pack,inside,a,b,c,d,times,eval];ring
set_option maxHeartbeats 1000000 in
theorem homogeneous (u e s t x y z:ℂ):
    eval (seven (u*e) (u*s) (u*t)) x y z=u^7*eval (seven e s t) x y z:=by
  rw [seven,seven,show 2*(u*t)+u*s-6*(u*e)=u*(2*t+s-6*e) by ring]
  generalize 2*t+s-6*e=r
  simp only [eval,pack,inside,times,a,b,c,d];ring
theorem blind (v:ℂ):on (seven 1) v=⟨0,0,0,0,0,0⟩:=by
  simp [on,seven,pack,times]
theorem position (s t:ℂ):lift (seven 1) s t=times (1-s/2) (pack 1 s (2*t+s-4)):=by
  simp only [lift,seven];rw [show 2*(1+t)+s-6*1=2*t+s-4 by ring]
macro "normSeven" : tactic => `(tactic|
  (simp only [A₀,A₁,position,den,n10,n20,n11,a00,a10,a20,a11,b00,b01,b02]
   simp only [pack,inside,a,b,c,d,times];ring))
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16384 in
theorem clear₀ (s t v:ℂ):A₀ (lift (seven 1)) s t v (4-s-t)=0:=by normSeven
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16384 in
theorem clear₁ (s t v:ℂ):A₁ (lift (seven 1)) s t v (4-s-t)=0:=by normSeven
theorem global (s t v:ℂ)(h:4-s-t≠0)(h':4-s-t+2≠0):
    ward₀ (lift (seven 1)) s t v=0 ∧ ward₁ (lift (seven 1)) s t v=0:=by
  have q:=clear (lift (seven 1)) s t v (4-s-t) rfl h h'
  have nd:den (4-s-t)≠0:=pow_ne_zero _ (mul_ne_zero h h')
  exact ⟨(mul_eq_zero.mp (q.1.trans (clear₀ s t v))).resolve_left nd,
    (mul_eq_zero.mp (q.2.trans (clear₁ s t v))).resolve_left nd⟩
#print axioms flat
#print axioms global
end
end AdS4CFT3.MellinD6MixedReference
