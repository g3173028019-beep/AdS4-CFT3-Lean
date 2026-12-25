import AdS4CFT3.TwistedQuadrature
/-! # Global variational inequalities for the three-chamber magnetic saddle
The interior equations alone do not make the BHZ solution a minimax:
on both thick tails the voltage variation has one allowed sign, and in
the exterior an arbitrary positive test density has a nonnegative cost.
These conditions yield a sharp quadratic completion, not just stationarity. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Charges Set MeasureTheory
def P (D:Charges)(v:ℝ):ℝ:= -D.sum*v^2/2+D.e*v+D.T/2
def loss (D:Charges)(t r v:ℝ):ℝ:=t*r*v+P D v*r^2
def J (D:Charges)(t r v:ℝ):ℝ:=t+(D.e-D.sum*v)*r
def slope (D:Charges)(t r v:ℝ):ℝ:=t*v+2*P D v*r
def volt (D:Charges)(v:ℝ):Prop:=v∈Icc (-D.c) D.a
theorem physical_poly {D:Charges}(hs:D.sum=2*Real.pi)(v:ℝ):bethePoly D v=P D v:=bethe_quadratic D hs v
theorem leftP (D:Charges):2*P D (-D.c)=(D.a+D.c)*(D.b+D.c)*(D.d-D.c):=by unfold P sum e T;ring
theorem rightP (D:Charges):2*P D D.a=(D.a+D.c)*(D.a+D.d)*(D.b-D.a):=by unfold P sum e T;ring
theorem P_interpolation (D:Charges)(v:ℝ):
    (D.a+D.c)*P D v=(D.a-v)*P D (-D.c)+(v+D.c)*P D D.a+D.sum/2*(D.a+D.c)*(v+D.c)*(D.a-v):=by unfold P;ring
theorem P_floor {D:Charges}(H:D.positive)(ho:D.ordered){v:ℝ}(V:volt D v):min (P D (-D.c)) (P D D.a)≤P D v:=by
  obtain ⟨a,b,c,d⟩:=H;have sumP:0<D.sum:=by unfold sum;positivity
  have l:0≤v+D.c:=by linarith [V.1]
  have r:0≤D.a-v:=by linarith [V.2]
  let m:=min (P D (-D.c)) (P D D.a)
  have L:m≤P D (-D.c):=min_le_left ..;have R:m≤P D D.a:=min_le_right ..
  apply le_of_mul_le_mul_left (a:=D.a+D.c) _ (by linarith)
  rw [P_interpolation]
  change (D.a+D.c)*m≤_
  nlinarith [mul_le_mul_of_nonneg_left L r,mul_le_mul_of_nonneg_left R l,
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg sumP.le (by norm_num:0≤(2:ℝ))) (add_nonneg a.le c.le)) l) r]
theorem P_nonneg {D:Charges}(H:D.positive)(ho:D.ordered){v:ℝ}(h:volt D v):0≤P D v:=by
  obtain ⟨a,b,c,d⟩:=H;have L:=leftP D;have R:=rightP D
  have l:0≤P D (-D.c):=by nlinarith [mul_nonneg (mul_nonneg (add_nonneg a.le c.le) (add_nonneg b.le c.le)) (sub_nonneg.mpr ho.2)]
  have r:0≤P D D.a:=by nlinarith [mul_nonneg (mul_nonneg (add_nonneg a.le c.le) (add_nonneg a.le d.le)) (sub_nonneg.mpr ho.1)]
  exact (le_min l r).trans (P_floor ⟨a,b,c,d⟩ ho h)
structure KKT (D:Charges)(μ t r v:ℝ):Prop where
  density:0≤r
  angle:volt D v
  price:μ≤slope D t r v
  vacuum:r*(slope D t r v-μ)=0
  contact:∀b,volt D b→0≤r*J D t r v*(v-b)
theorem density_completion {D:Charges}{μ t r v:ℝ}(K:KKT D μ t r v)(x:ℝ):
    loss D t x v=loss D t r v+μ*(x-r)+P D v*(x-r)^2+(slope D t r v-μ)*x:=by
  have E:=K.vacuum;unfold loss slope at *;linear_combination -E
theorem angular_completion (D:Charges)(t r v w:ℝ):
    loss D t r v-loss D t r w=r*J D t r v*(v-w)+(D.sum/2)*r^2*(w-v)^2:=by unfold loss P J;ring
theorem density_floor {D:Charges}{μ t r v x:ℝ}(K:KKT D μ t r v)(hx:0≤x):
    loss D t r v+μ*(x-r)+P D v*(x-r)^2≤loss D t x v:=by
  rw [density_completion K x];linarith [mul_nonneg (sub_nonneg.mpr K.price) hx]
theorem voltage_gap {D:Charges}{μ t r v b:ℝ}(K:KKT D μ t r v)(hb:volt D b):
    (D.sum/2)*r^2*(b-v)^2≤loss D t r v-loss D t r b:=by rw [angular_completion];linarith [K.contact b hb]
private theorem posEnds {D:Charges}(H:D.positive){μ:ℝ}(hμ:0<μ):0<L D μ ∧ 0<R D μ:=by
  rcases H with ⟨a,b,c,d⟩;unfold L R;constructor <;>positivity
theorem leftKKT {D:Charges}(H:D.positive){μ u:ℝ}(hμ:0<μ)(hu:u∈Icc 0 1):
    let (t,r,_,_):=leftCell D μ u;KKT D μ t r (-D.c):=by
  obtain ⟨a,b,c,d⟩:=H;obtain ⟨l,_⟩:=posEnds ⟨a,b,c,d⟩ hμ
  let F:=leftCell D μ u;let t:=F.1;let r:=F.2.1;let w:=F.2.2.1;let Y:=F.2.2.2
  have A:w=(-D.c)*r ∧ μ= -D.c*t+(-D.sum*D.c^2-2*D.e*D.c+D.T)*r ∧ -Y=residual D t r w:=left_bae_data ⟨a,b,c,d⟩ μ u
  have rn:0≤r:=by change 0≤mix 0 (L D μ) u;unfold mix;simp only [mul_zero,zero_add];exact mul_nonneg hu.1 l.le
  have Yn:0≤Y:=by change 0≤mix (μ/D.c) 0 u;unfold mix;simpa only [mul_zero,add_zero] using mul_nonneg (sub_nonneg.mpr hu.2) (div_nonneg hμ.le c.le)
  have eq:slope D t r (-D.c)=μ:=by unfold slope P;rw [A.2.1];ring
  have je:J D t r (-D.c)= -Y:=by have e:=A.2.2;rw [A.1] at e;unfold residual at e;unfold J;linear_combination -e
  change KKT D μ t r (-D.c);refine ⟨rn,⟨le_rfl,by linarith⟩,eq.ge,by rw [eq,sub_self,mul_zero],?_⟩
  intro v hv;rw [je];exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos rn (neg_nonpos.mpr Yn)) (sub_nonpos.mpr hv.1)
theorem rightKKT {D:Charges}(H:D.positive){μ u:ℝ}(hμ:0<μ)(hu:u∈Icc 0 1):
    let (t,r,_,_):=rightCell D μ u;KKT D μ t r D.a:=by
  obtain ⟨a,b,c,d⟩:=H;obtain ⟨_,rr⟩:=posEnds ⟨a,b,c,d⟩ hμ
  let F:=rightCell D μ u;let t:=F.1;let r:=F.2.1;let w:=F.2.2.1;let Y:=F.2.2.2
  have A:w=D.a*r ∧ μ=D.a*t+(-D.sum*D.a^2+2*D.e*D.a+D.T)*r ∧ Y=residual D t r w:=right_bae_data ⟨a,b,c,d⟩ μ u
  have rn:0≤r:=by change 0≤mix (R D μ) 0 u;unfold mix;simpa only [mul_zero,add_zero] using mul_nonneg (sub_nonneg.mpr hu.2) rr.le
  have Yn:0≤Y:=by change 0≤mix 0 (μ/D.a) u;unfold mix;simpa only [mul_zero,zero_add] using mul_nonneg hu.1 (div_nonneg hμ.le a.le)
  have eq:slope D t r D.a=μ:=by unfold slope P;rw [A.2.1];ring
  have je:J D t r D.a=Y:=by have e:=A.2.2;rw [A.1] at e;unfold residual at e;unfold J;linear_combination -e
  change KKT D μ t r D.a;refine ⟨rn,⟨by linarith,le_rfl⟩,eq.ge,by rw [eq,sub_self,mul_zero],?_⟩
  intro v hv;rw [je];exact mul_nonneg (mul_nonneg rn Yn) (sub_nonneg.mpr hv.2)
theorem midKKT {D:Charges}(H:D.positive){μ u:ℝ}(hμ:0<μ)(hu:u∈Icc 0 1):
    let (t,r,w):=midCell D μ u;KKT D μ t r (w/r):=by
  obtain ⟨a,b,c,d⟩:=H;obtain ⟨l,rr⟩:=posEnds ⟨a,b,c,d⟩ hμ
  let F:=midCell D μ u;let t:=F.1;let r:=F.2.1;let w:=F.2.2
  have data:t=D.sum*w-D.e*r ∧ μ=D.e*w+D.T*r:=mid_bae_data ⟨a,b,c,d⟩ μ u
  have rp:0<r:=by
    change 0<mix (L D μ) (R D μ) u
    rcases lt_or_ge u 1 with z|z
    · unfold mix;exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr z) l) (mul_nonneg hu.1 rr.le)
    · rw [le_antisymm hu.2 z];simp [mix,rr]
  have vol:volt D (w/r):=by
    change -D.c≤w/r ∧ w/r≤D.a
    rw [le_div_iff₀ rp,div_le_iff₀ rp]
    change -D.c*mix (L D μ) (R D μ) u≤mix (-D.c*L D μ) (D.a*R D μ) u ∧ mix (-D.c*L D μ) (D.a*R D μ) u≤D.a*mix (L D μ) (R D μ) u
    unfold mix;constructor
    · nlinarith only [mul_nonneg (mul_nonneg hu.1 rr.le) (add_nonneg a.le c.le)]
    · nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) l.le) (add_nonneg a.le c.le)]
  have je:J D t r (w/r)=0:=by unfold J;rw [data.1];field_simp [rp.ne'];ring
  have eq:slope D t r (w/r)=μ:=by unfold slope P;rw [data.1,data.2];field_simp [rp.ne'];ring
  change KKT D μ t r (w/r);refine ⟨rp.le,vol,eq.ge,by rw [eq,sub_self,mul_zero],?_⟩
  intro b h;rw [je,mul_zero,zero_mul]
theorem outsideL {D:Charges}(H:D.positive){μ t:ℝ}(h:t≤tA D μ):KKT D μ t 0 (-D.c):=by
  rcases H with ⟨a,b,c,d⟩;have e: t*D.c≤ -μ:=(le_div_iff₀ c).mp h
  refine ⟨le_rfl,⟨le_rfl,by linarith⟩,?_,by ring,by intro;intro;simp⟩;simp [slope];linarith
theorem outsideR {D:Charges}(H:D.positive){μ t:ℝ}(h:tD D μ≤t):KKT D μ t 0 D.a:=by
  rcases H with ⟨a,b,c,d⟩;have e:μ≤t*D.a:=(div_le_iff₀ a).mp h
  exact ⟨le_rfl,⟨by linarith,le_rfl⟩,by simpa only [slope,mul_zero,add_zero] using e,by ring,by intro;intro;simp⟩
#print axioms density_floor
#print axioms voltage_gap
#print axioms midKKT
#print axioms leftKKT
#print axioms rightKKT
end AdS4CFT3.Twisted.FlavorCertificate

