import AdS4CFT3.D4FluxCoincidentWeylProjection

/-! # All minimal occupation and root selections at a repeated right flux

The equal right GNO labels set the two signed right-root costs to zero.
This is precisely where replacing the stabilizer by two independent
abelian factors would give an incorrect degeneracy. The color-flow
parameter now ranges over a full integer interval; both right root
choices are permitted, including simultaneous selection of both. Their
signs and factor 1/2 supply the actual U(2) Weyl numerator. -/
noncomputable section
namespace AdS4CFT3.D4FluxCoincidentGroundFlows
open D4FluxRankTwoGroundTransport
def allowedRoot (p m:Bool):RootTerms:=⟨false,false,p,m⟩
def flow (k s d x:ℤ) (p m:Bool):Matter:=⟨k*(s+d)+bit p-bit m-x,k*d-bit p+bit m+x,x,k*s-x⟩
theorem minimal {k s d:ℤ} (D:0<d) {r:RootTerms} {t:Matter}
    (bal:balanced k s d 0 r t) (ph:physical t):
    grade2 s d 0 r t=ground2 k s d 0 ↔
      ∃(p m:Bool) (x:ℤ),0≤x ∧ x≤k*s ∧ r=allowedRoot p m ∧ t=flow k s d x p m := by
  rw [exact_grade D.le le_rfl bal];simp only [excess,add_zero,zero_mul]
  constructor
  · intro F
    have U:=mul_nonneg D.le (bit_nonneg r.lp);have V:=mul_nonneg D.le (bit_nonneg r.lm)
    have u:r.lp=false:=(bit_eq _).mp ((mul_eq_zero.mp (show d*bit r.lp=0 by omega)).resolve_left D.ne')
    have v:r.lm=false:=(bit_eq _).mp ((mul_eq_zero.mp (show d*bit r.lm=0 by omega)).resolve_left D.ne')
    have eq:t=flow k s d t.c r.rp r.rm:=by
      calc t=solution k s d 0 r t.c:=(all_flows ..).1 bal
           _=_:=by simp [flow,solution,netL,netR,u,v,bit];constructor <;>ring
    have hh:=congrArg Matter.f eq
    have le:t.c≤k*s:=by change t.f=k*s-t.c at hh;have q:=ph.2.2.2;omega
    have ar:r=allowedRoot r.rp r.rm:=by cases r;simpa [allowedRoot] using And.intro u v
    exact ⟨r.rp,r.rm,t.c,ph.2.2.1,le,ar,eq⟩
  · rintro ⟨p,m,x,_,_,rfl,rfl⟩;simp [allowedRoot,bit]
theorem every {k s d x:ℤ} (K:0<k) (S:0≤s) (D:0<d) (x0:0≤x) (bound:x≤k*s) (p m:Bool):
    let r:=allowedRoot p m; let t:=flow k s d x p m
    physical t ∧ balanced k s d 0 r t ∧ grade2 s d 0 r t=ground2 k s d 0 := by
  dsimp only
  have kd:=mul_pos K D
  have e:k*(s+d)=k*s+k*d:=by ring
  have phys:physical (flow k s d x p m):=by
    cases p <;>cases m <;>simp [physical,flow,bit,e] <;>omega
  have bal:balanced k s d 0 (allowedRoot p m) (flow k s d x p m):=by
    rw [all_flows];cases p <;>cases m <;>simp [solution,flow,netL,netR,allowedRoot,bit] <;>constructor <;>ring
  exact ⟨phys,bal,(minimal D bal phys).2 ⟨p,m,x,x0,bound,rfl,rfl⟩⟩
def rootWeight (p m:Bool):ℂ:=((-1:ℂ)^(p.toNat+m.toNat))/2
theorem signed (x y:ℕ) (X Y:ℕ→ℂ) (u v:ℂ):
    (∑p:Bool,∑m:Bool,rootWeight p m*(if p=m then X x*Y y else if p then u else v))=
    (2*X x*Y y-u-v)/2 := by
  simp [rootWeight,Fintype.sum_bool];ring
end AdS4CFT3.D4FluxCoincidentGroundFlows
#print axioms AdS4CFT3.D4FluxCoincidentGroundFlows.minimal
#print axioms AdS4CFT3.D4FluxCoincidentGroundFlows.every
