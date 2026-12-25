import AdS4CFT3.MellinEvenKKWard
/-! # Universal first-threshold N=8 Ward equation for p=4,6,8,...

Write p=4+2n, H=n/2, t_physical=1+2v, u_physical=1−2v. The three
pure R-symmetry-square coefficients vanish at every generic point.
Bose-even X and reflected Y obey a single, explicitly charge-dependent
finite-difference equation on this shell. No dynamical OPE inputs enter. -/
namespace AdS4CFT3.MellinEvenKKThreshold
open MellinWard MellinR4Vertex MellinD6MixedWard MellinD6MixedCurvature MellinEvenKKWard
noncomputable section
def H (n:ℕ):ℂ:=(n:ℂ)/2
def T (n:ℕ)(v:ℂ):=2*(v-H n)
def U (n:ℕ)(v:ℂ):= -2*(v+H n)
def tag (n:ℕ)(M:Amp):Amp:=fun _ t=>M (p (n+1)) t
abbrev sh (n:ℕ)(M:Amp)(v:ℂ):=on (tag n M) v
structure Regular (n:ℕ)(v:ℂ):Prop where
  zero:v+H n≠0
  one:v+H n-1≠0
  other:v-H n-1≠0
structure Input (n:ℕ)(M:Amp):Prop where
  first:∀v b:ℂ,Regular n v→ward₀ (liftK (n+1) M) (p (n+1)) (T n v) b=0
  second:∀v b:ℂ,Regular n v→ward₁ (liftK (n+1) M) (p (n+1)) (T n v) b=0
theorem degree (n:ℕ):p (n+1)=4*H n+4:=by unfold p H;push_cast;ring
theorem coords (n:ℕ)(v:ℂ):4-p (n+1)-T n v=U n v ∧ T n v+(n+1:ℕ)=1+2*v:=by
  simp only [p,T,U,H,Nat.cast_succ];constructor <;>ring
theorem r₀ {n:ℕ}{v:ℂ}(G:Regular n v):U n v≠0:=by unfold U;exact mul_ne_zero (by norm_num) G.zero
theorem r₂ {n:ℕ}{v:ℂ}(G:Regular n v):U n v+2≠0:=by rw [show U n v+2= -2*(v+H n-1) by unfold U;ring];exact mul_ne_zero (by norm_num) G.one
theorem vanish {n:ℕ}{M:Amp}(W:Input n M)(v b:ℂ)(G:Regular n v):
    B₀ (n+1) (trans (n+1) M) (p (n+1)) (T n v) b (U n v)=0 ∧
    B₁ (n+1) (trans (n+1) M) (p (n+1)) (T n v) b (U n v)=0:=by
  have h:=clear (liftK (n+1) M) (p (n+1)) (T n v) b (U n v) (coords n v).1 (r₀ G) (r₂ G)
  have f:=clear_shift (n+1) M (p (n+1)) (T n v) b (U n v)
  have a:=h.1.trans f.1;have e:=h.2.trans f.2
  rw [W.first v b G,mul_zero] at a;rw [W.second v b G,mul_zero] at e
  exact ⟨(mul_eq_zero.mp a.symm).resolve_left (threshold_ne _),(mul_eq_zero.mp e.symm).resolve_left (threshold_ne _)⟩
theorem quad {n:ℕ}{M:Amp}(W:Input n M)(v:ℂ)(G:Regular n v):
    (sh n M v).yy=0 ∧ (sh n M v).yz=0 ∧ (sh n M v).zz=0:=by
  have e (b:ℂ):B₀ (n+1) (trans (n+1) M) (p (n+1)) (T n v) b (U n v)=
      den (U n v)*(p (n+1)-2)*(b^2*(sh n M v).yy+b*(b-1)*(sh n M v).yz+(b-1)^2*(sh n M v).zz):=by
    have eq:MellinEvenKKWard.trans (n+1) M (p (n+1)) (T n v)=sh n M v:=by simp only [MellinEvenKKWard.trans,on,tag,(coords n v).2]
    simp only [B₀,n₁,n₂,n₃,sub_self,mul_zero,zero_mul,add_zero,eq,a00];ring
  have h₁:p (n+1)-2≠0:=by
    rw [show p (n+1)-2=2*((n+1:ℕ):ℂ) by unfold p;ring];exact mul_ne_zero (by norm_num) (by exact_mod_cast n.succ_ne_zero)
  have hd:den (U n v)≠0:=pow_ne_zero _ (mul_ne_zero (r₀ G) (r₂ G))
  have z (b:ℂ):b^2*(sh n M v).yy+b*(b-1)*(sh n M v).yz+(b-1)^2*(sh n M v).zz=0:=
    (mul_eq_zero.mp ((e b).symm.trans (vanish W v b G).1)).resolve_left (mul_ne_zero hd h₁)
  exact ⟨by linear_combination z 1,by linear_combination (z (-1)-z 1-4*z 0)/2,by linear_combination z 0⟩
def JH (h:ℂ)(X Y:ℂ→ℂ)(v:ℂ):=
  -2*(v+h)^2*(v+h-1)*(X v+Y v)+(v-h-1)*(v+h-1)*((4*v-4)*X (v-1)+(2*v+2*h-1)*Y (v-1))-
  2*(v-h-1)*(v-h-2)^2*X (v-2)
theorem equation {n:ℕ}{M:Amp}(W:Input n M)(v:ℂ)(G:Regular n v):
    JH (H n) (fun u=>(sh n M u).xx) (fun u=>(sh n M u).xy) v=0:=by
  have y:=(quad W v G).1
  have tr (z:ℂ):trans (n+1) M (p (n+1)) (T n z)=sh n M z:=by
    simp only [MellinEvenKKWard.trans,on,tag,(coords n z).2]
  have e:B₁ (n+1) (trans (n+1) M) (p (n+1)) (T n v) 1 (U n v)=
      16*(v-H n-1)*(v+H n-1)*JH (H n) (fun u=>(sh n M u).xx) (fun u=>(sh n M u).xy) v:=by
    simp only [B₁,n₁,n₂,n₃,sub_self,mul_zero,zero_mul,sub_zero,
      show T n v-2=T n (v-1) by unfold T;ring,show T n v-4=T n (v-2) by unfold T;ring,tr]
    simp only [den,U,T,degree,n10,n20,b00,b01,b02,JH,y];ring
  exact (mul_eq_zero.mp (e.symm.trans (vanish W v 1 G).2)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) G.other) G.one)
#print axioms equation
end
end AdS4CFT3.MellinEvenKKThreshold
