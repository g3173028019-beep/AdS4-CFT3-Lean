import AdS4CFT3.RenyiFields
import AdS4CFT3.RenyiFourBulk
/-! # Tensor curvature of unequal-charge hyperbolic STU metrics
No Einstein equation is presumed in deriving the radial, temporal and
angular components. Products are jets of separate warp functions, and A
denotes the area coefficient, not spatial radius. -/
noncomputable section
namespace AdS4CFT3.Renyi.Four
open Real Graviton
def warped(A A₁ A₂ U U₁ U₂ H:ℝ)(i:I):Grid:=
  if i=0 then ⟨1/U,-U₁/U^2,0,2*U₁^2/U^3-U₂/U^2,0,0,0⟩
  else if i=1 then ⟨U,U₁,0,U₂,0,0,0⟩
  else if i=2 then ⟨A*H,A₁*H,2*A*H,A₂*H,2*A₁*H,2*A₁*H,4*A*H⟩
  else ⟨A,A₁,0,A₂,0,0,0⟩
def timeRic(A A₁ U₁ U₂:ℝ):= -U₂/2-U₁*A₁/(2*A)
def warpRic(A A₁ A₂ U U₁ U₂:ℝ)(i:I):=
  if i=0 then timeRic A A₁ U₁ U₂-U*A₂/A+U*A₁^2/(2*A^2)
  else if i=1 then timeRic A A₁ U₁ U₂ else (-1-(U₁*A₁+U*A₂)/2)/A
set_option maxHeartbeats 1800000 in
theorem tensor(A A₁ A₂ U U₁ U₂ H:ℝ)(ha:A≠0)(hu:U≠0)(hh:H≠0)(i j:I):
    ricci (warped A A₁ A₂ U U₁ U₂ H) i j=
    if i=j then (warped A A₁ A₂ U U₁ U₂ H i).v*warpRic A A₁ A₂ U U₁ U₂ i else 0:=by
  fin_cases i <;> fin_cases j <;> norm_num [ricci,Fin.sum_univ_four,dGamma,gamma,dnum,num,warped,Graviton.d,dd,warpRic,timeRic] <;> field_simp [ha,hu,hh] <;> ring
def area1(A w:ℝ):=A*w/2
def area2(A w v:ℝ):=A*(w^2/4-v/2)
def Uval(A r:ℝ):=A-r^2/A
def U1(A r w:ℝ):=A*w/2-2*r/A+r^2*w/(2*A)
def U2(A r w v:ℝ):=A*(w^2/4-v/2)+(-2+2*r*w-r^2*(w^2/4+v/2))/A
def potential(A w v:ℝ):=A*(w^2-v)/2
def chargeTerm(A r w v:ℝ):=(4-2*r*w+r^2*v)/(4*A)
def matter(A r w v:ℝ)(i:I):= -potential A w v/2+
  (if i=0 then (Uval A r)*(v-w^2/4)/2 else 0)+
  (if i=0 ∨ i=1 then chargeTerm A r w v else -chargeTerm A r w v)
lemma einstein_reduction(A r w v:ℝ)(ha:A≠0)(i:I):
    warpRic A (area1 A w) (area2 A w v) (Uval A r) (U1 A r w) (U2 A r w v) i=matter A r w v i:=by
  fin_cases i <;> norm_num [warpRic,timeRic,matter,area1,area2,Uval,U1,U2,potential,chargeTerm] <;> field_simp [ha] <;> ring
lemma area_first (b:V){r:ℝ}(hl:∀i,0<r+b i):HasDerivAt (area b) (area1 (area b r) (invsum b r)) r:=by
  have pp:0<P b r:=mul_pos (mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)) (hl 3)
  apply ((dpoly b r).sqrt pp.ne').congr_deriv
  rw [logarithmic _ (fun i=>(hl i).ne')]
  change P b r*invsum b r/(2*area b r)=_
  unfold area1;have a:area b r^2=P b r:=sq_sqrt pp.le
  rw [←a];field_simp [(sqrt_pos.mpr pp).ne'] <;> ring
lemma area_second(b:V){r:ℝ}(hl:∀i,0<r+b i):HasDerivAt (fun t=>area1 (area b t) (invsum b t)) (area2 (area b r) (invsum b r) (invsq b r)) r:=by
  apply (((area_first b hl).fun_mul (invsumD b (fun i=>(hl i).ne'))).div_const 2).congr_deriv
  unfold area1 area2;ring
lemma lapse_eq(b:V){r:ℝ}(hp:0<P b r):lapse b r=Uval (area b r) r:=by
  have h:area b r^2=P b r:=sq_sqrt hp.le
  unfold lapse Uval;rw [←h];field_simp [(sqrt_pos.mpr hp).ne'] <;> ring
lemma lapse_first(b:V){r:ℝ}(hl:∀i,0<r+b i):HasDerivAt (lapse b) (U1 (area b r) r (invsum b r)) r:=by
  have pp:0<P b r:=mul_pos (mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)) (hl 3)
  have a:area b r≠0:=(sqrt_pos.mpr pp).ne'
  have dA:=area_first b hl
  apply (((dpoly b r).fun_sub ((hasDerivAt_id' r).fun_pow 2)).fun_div dA a).congr_deriv
  rw [logarithmic _ (fun i=>(hl i).ne')]
  rw [←show invsum b r=sum4 (fun i=>1/(r+b i)) from rfl]
  have h:area b r^2=P b r:=sq_sqrt pp.le
  rw [←h];unfold U1 area1;field_simp [a] <;> ring
lemma lapse_second(b:V){r:ℝ}(hl:∀i,0<r+b i):HasDerivAt (fun t=>U1 (area b t) t (invsum b t)) (U2 (area b r) r (invsum b r) (invsq b r)) r:=by
  have pp:0<P b r:=mul_pos (mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)) (hl 3)
  have a:area b r≠0:=(sqrt_pos.mpr pp).ne'
  have dA:=area_first b hl
  have x:=hasDerivAt_id' r
  have dw:=invsumD b (fun i=>(hl i).ne')
  apply ((((dA.fun_mul dw).div_const 2).fun_sub ((x.const_mul 2).fun_div dA a)).fun_add ((((x.fun_pow 2).fun_mul dw).fun_div (dA.const_mul 2) (mul_ne_zero (by norm_num) a)))).congr_deriv
  unfold U2 area1;field_simp [a] <;> ring
end AdS4CFT3.Renyi.Four
