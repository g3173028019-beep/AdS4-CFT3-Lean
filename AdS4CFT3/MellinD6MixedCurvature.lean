import AdS4CFT3.MellinD6MixedSupport
/-! # An explicit independent curvature contact for 2244

This is an ambiguity witness, **not** a value for any M-theory Wilson
coefficient. Its unit highest degree-six symbol is (t−u)² times the
standard polarization square. It therefore cannot alter the protected
degree-seven D⁶R⁴ flat limit, even though its finite-AdS spin-two
measured logarithm is nonzero. -/
namespace AdS4CFT3.MellinD6MixedCurvature
open MellinWard MellinR4Vertex MellinD6MixedWard
noncomputable section
def ca (e s r:ℂ):=(r-s)*(r+s)*(9009*r^4-9009*r^2*s^2-33264*e*r^2*s-18396*e^2*r^2-
  27972*e^2*s^2-85120*e^3*s-60608*e^4)
def cb (e s r:ℂ):= -4*(r-s)*(9009*r^4*s+41580*e*r^4-169092*e*r^3*s-198576*e^2*r^3-
  9009*r^2*s^3+77616*e*r^2*s^2+783216*e^2*r^2*s+401520*e^3*r^2+16632*e*r*s^3-
  410256*e^2*r*s^2-1744960*e^3*r*s-9536*e^4*r-29232*e^2*s^3+697872*e^3*s^2+
  1014528*e^4*s-761088*e^5)
def cc (e s r:ℂ):=4*(r-s)*(s-4*e)*(9009*r^3*s-24948*e*r^3-9009*r^2*s^2-24948*e*r^2*s+
  140616*e^2*r^2+33264*e*r*s^2+22176*e^2*r*s-334992*e^3*r-60984*e^2*s^2+
  78736*e^3*s+284448*e^4)
def cd (e s r:ℂ):= -8*(s-4*e)*(9009*r^4*s-24948*e*r^4-9009*r^2*s^3+296604*e*r^2*s^2-
  1106784*e^2*r^2*s+904848*e^3*r^2+721840*e^3*s^2-3563200*e^4*s+4024320*e^5)
def make (e s r:ℂ):Quad ℂ:=times (1/144144) ⟨ca e s r,cb e s r,cb e s (-r),cc e s r,cd e s r,cc e s (-r)⟩
def six (e s t:ℂ):Quad ℂ:=make e s (2*t+s-6*e)
theorem crossing (e s t:ℂ):six e s (6*e-s-t)=swap (six e s t):=by
  have A (r:ℂ):ca e s (-r)=ca e s r:=by unfold ca;ring
  have B (r:ℂ):cd e s (-r)=cd e s r:=by unfold cd;ring
  simp only [six,show 2*(6*e-s-t)+s-6*e= -(2*t+s-6*e) by ring,make,swap,times,neg_neg,A,B]
theorem flat (s t x y z:ℂ):
    eval (six 0 s t) x y z=(2*t+s)^2*(t*(-s-t)*x+s*t*y+s*(-s-t)*z)^2:=by
  simp only [six,make,ca,cb,cc,cd,times,eval];ring
theorem homogeneous (α e s t x y z:ℂ):
    eval (six (α*e) (α*s) (α*t)) x y z=α^6*eval (six e s t) x y z:=by
  rw [six,six,show 2*(α*t)+α*s-6*(α*e)=α*(2*t+s-6*e) by ring]
  generalize 2*t+s-6*e=r
  simp only [eval,make,times,ca,cb,cc,cd];ring
def den (u:ℂ):=(u*(u+2))^2
def n10 (s u:ℂ):=((2-s)*(u+2))^2
def n20 (s:ℂ):=((2-s)*(4-s))^2
def n11 (s t:ℂ):=((2-s)*(2-t))^2
def A₀ (M:Amp)(s t b u:ℂ):=
  den u*a00 s t b (M s t)+n10 s u*a10 s t b (M (s-2) t)+n20 s*a20 s t b (M (s-4) t)+n11 s t*a11 s t b (M (s-2) (t-2))
def A₁ (M:Amp)(s t b u:ℂ):=
  den u*b00 s t b (M s t)+n10 t u*b01 s t b (M s (t-2))+n20 t*b02 s t b (M s (t-4))-
  n10 s u*a10 s t b (M (s-2) t)-2*n11 s t*a11 s t b (M (s-2) (t-2))-n20 s*a20 s t b (M (s-4) t)
theorem clear (M:Amp)(s t b u:ℂ)(hs:4-s-t=u)(h:u≠0)(h':u+2≠0):
    den u*ward₀ M s t b=A₀ M s t b u ∧ den u*ward₁ M s t b=A₁ M s t b u:=by
  simp only [ward₀,ward₁,hs,A₀,A₁,den,n10,n20,n11,r10,r20,r11]
  constructor <;> field_simp [h,h'] <;> ring
/-- The displacement r=2t+s−4 is for the *shifted* mixed measure. This
parameterization removes spurious powers before the ring certificate. -/
theorem position (s t:ℂ):lift (six 1) s t=times (1-s/2) (make 1 s (2*t+s-4)):=by
  simp only [lift,six];rw [show 2*(1+t)+s-6*1=2*t+s-4 by ring]
macro "expandContact" : tactic => `(tactic|
  (simp only [A₀,A₁,position,den,n10,n20,n11,a00,a10,a20,a11,b00,b01,b02]
   simp only [make,ca,cb,cc,cd,times]
   ring))
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 16384 in
theorem certificate₀ (s t b:ℂ):A₀ (lift (six 1)) s t b (4-s-t)=0:=by expandContact
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16384 in
theorem certificate₁ (s t b:ℂ):A₁ (lift (six 1)) s t b (4-s-t)=0:=by expandContact
theorem global (s t b:ℂ)(h:4-s-t≠0)(h':4-s-t+2≠0):
    ward₀ (lift (six 1)) s t b=0 ∧ ward₁ (lift (six 1)) s t b=0:=by
  have q:=clear (lift (six 1)) s t b (4-s-t) rfl h h'
  have nd:den (4-s-t)≠0:=pow_ne_zero _ (mul_ne_zero h h')
  exact ⟨(mul_eq_zero.mp (q.1.trans (certificate₀ s t b))).resolve_left nd,
    (mul_eq_zero.mp (q.2.trans (certificate₁ s t b))).resolve_left nd⟩
theorem wards:Ward (six 1):=by
  have W (v b:ℂ)(hv:Good v):=global 4 (2*v) b
    (by intro h;apply hv.1;linear_combination -h/2) (by intro h;apply hv.2;linear_combination -h/2)
  exact ⟨fun v b g=>(W v b g).1,fun v b g=>(W v b g).2⟩
#print axioms global
end
end AdS4CFT3.MellinD6MixedCurvature
