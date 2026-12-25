import AdS4CFT3.MellinTwistFourAll
/-! # The actual mixed 2244 Witten exchange towers on the twist-four slice
The pole prescription is the p=4 case of Alday–Zhou arXiv:2006.12505 and
Alday–Chester–Raj arXiv:2107.10274 §2.3 (three s/t/u channels). Here s=4,
t=1+q, u=1−q, and the amplitude below has the overall π³ stripped.
No mixed OPE coefficient has been supplied to the descendant sums. -/
namespace AdS4CFT3.MellinMixedExchange
open Real MellinScalarTower MellinSpin MellinPole MellinGrid
noncomputable section
def resolv (s:ℂ)(m:ℕ):ℂ:=(weight m:ℂ)/(p m-s)
theorem allsum (s:ℂ):HasSum (resolv s) (-F s):=by
  apply (summable s).hasSum.neg.congr_fun;intro m
  unfold resolv term;rw [show p m-s= -(s-p m) by ring,div_neg]
def sw (m:ℕ):ℂ:=2*(weight m:ℂ)/(p m*(p m+2)*(p m-4)*(2-p m))
def tw (q:ℂ)(m:ℕ):ℂ:=(q+2)*(q+4)*(weight m:ℂ)/(p m*(p m+2)*(p m+4)*(p m-q))
theorem pn₅ (m:ℕ):p m+4≠0:=by unfold p;exact_mod_cast (show pole m+4≠0 by have:=pole_pos m;linarith)
theorem cm₅:HasSum (fun m:ℕ=>(weight m:ℂ)/(p m+4)) (3*(π:ℂ)/16):=by
  have hv:=negative 2
  norm_num [weight,BallJacobi.rising,Finset.prod_range_succ,Nat.factorial_succ] at hv
  have e:F (-4)= -3*(π:ℂ)/16:=by
    unfold fn at hv;have hn:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
    rw [(div_eq_iff hn).mp hv];ring
  rw [show (fun m:ℕ=>(weight m:ℂ)/(p m+4))=resolv (-4) from funext (fun m=>by simp [resolv])]
  simpa only [e,neg_div,neg_mul,neg_neg] using allsum (-4)
theorem sc :HasSum sw (-5*(π:ℂ)/96):=by
  have h₂:=allsum 2;have h₄:=allsum 4
  rw [show F 2=0 by simpa using MellinShift.even_zero 0,neg_zero] at h₂
  rw [show F 4=0 by convert MellinShift.even_zero 1 using 1 <;>norm_num,neg_zero] at h₄
  have H:=(((cm₃.mul_left (1/24:ℂ)).add (h₂.mul_left (1/8:ℂ))).sub (h₄.mul_left (1/24:ℂ))).sub (cm₁.mul_left (1/8:ℂ))
  convert! H.congr_fun (g:=sw) ?_ using 1
  · ring
  intro m
  have a:=pn m;have b:=pn' m
  have c:p m-2≠0:=sub_ne_zero.mpr (by have r:=MellinShift.regularEven 1 m;norm_num at r;exact fun z=>r z.symm)
  have d:p m-4≠0:=sub_ne_zero.mpr (by have r:=MellinShift.regularEven 2 m;norm_num at r;exact fun z=>r z.symm)
  have c':2-p m≠0:=by intro e;apply c;linear_combination -e
  change sw m=1/24*(_/(p m+2))+1/8*resolv 2 m-1/24*resolv 4 m-1/8*(_/p m)
  unfold resolv sw;field_simp [a,b,c,d,c'];ring
def cross (q:ℂ):ℂ:= -F q/q+(π:ℂ)*(-3*q/128-11/64-1/(2*q))
theorem tc {q:ℂ}(hq:q≠0)(hr:Regular q):HasSum (tw q) (cross q):=by
  have H:=(((cm₅.mul_left (-(q+2)/8)).add (cm₃.mul_left ((q+4)/4))).add ((allsum q).mul_left (1/q))).sub (cm₁.mul_left ((q+2)*(q+4)/(8*q)))
  convert! H.congr_fun (g:=tw q) ?_ using 1
  · unfold cross;field_simp [hq];ring
  · intro m
    have hn:=pn m;have hp:=pn' m;have h5:=pn₅ m;have hs:=sub_ne_zero.mpr (hr m).symm
    change tw q m= -(q+2)/8*(_/(p m+4))+(q+4)/4*(_/(p m+2))+1/q*resolv q m-(q+2)*(q+4)/(8*q)*(_/(p m))
    unfold tw resolv;field_simp [hq,hn,hp,h5,hs];ring

def scol (t x y z:ℂ):=(6-2*t)*((-2-2*t)*x^2+12*x*y)+24*(t+1)*x*z
def direct (q x y z:ℂ):=128*(∑'m,sw m)*scol (1+q) x y z
def tchan (q x y z:ℂ):=4096*(∑'m,tw q m)*x*z
def uchan (q x y z:ℂ):=4096*(∑'m,tw q m)*x*y
theorem y₁₁ {q:ℂ}(hn:q≠0)(hr:Regular q):
    MellinRCurrent.select (direct q)= -320*(π:ℂ) ∧ MellinRCurrent.select (tchan q)=2048*cross q ∧ MellinRCurrent.select (uchan q)=2048*cross q:=by
  simp only [direct,tchan,uchan,sc.tsum_eq,(tc hn hr).tsum_eq,MellinRCurrent.select,MellinRCurrent.R,MellinSinglet.components,scol]
  constructor
  · ring
  constructor <;>ring
theorem singlet {q:ℂ}(hn:q≠0)(hr:Regular q):
    MellinSinglet.sing (direct q)=(π:ℂ)*(80/3-80/3*q^2) ∧ MellinSinglet.sing (tchan q)=512*cross q ∧ MellinSinglet.sing (uchan q)=512*cross q:=by
  simp only [direct,tchan,uchan,sc.tsum_eq,(tc hn hr).tsum_eq,MellinSinglet.sing,MellinSinglet.project,MellinSinglet.components,scol]
  constructor
  · ring
  constructor <;>ring
#print axioms y₁₁
#print axioms singlet
end
end AdS4CFT3.MellinMixedExchange
