import AdS4CFT3.MagneticHorizon
/-! # Eliminating all horizon scalars in favor of magnetic charges
The physically regular magnetic chamber has three negative charges and one
positive charge. Their product fixes the sign of the square root. No
charge-only entropy expression is used as input. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Charges
def F2 (n:Charges):ℝ:=(n.a*n.b+n.a*n.c+n.a*n.d+n.b*n.c+n.b*n.d+n.c*n.d)/2-squares n/4
def theta (n:Charges):ℝ:=(F2 n)^2-4*n.prod
def dualProd (x:Charges):ℝ:=(2*x.a-1)*(2*x.b-1)*(2*x.c-1)*(2*x.d-1)
theorem flux_product {x n:Charges}{r:ℝ}(h:Attractor r x n):
    n.prod=(8*r^2)^4*x.prod*dualProd x:=by
  obtain ⟨ha,hb,hc,hd⟩:=h;unfold prod dualProd;rw [ha,hb,hc,hd];unfold quadCharge;ring
theorem flux_F2 {x n:Charges}{r:ℝ}(h:Attractor r x n)(hs:x.sum=1):
    F2 n=(8*r^2)^2*(4*x.prod+dualProd x/4):=by
  have hh:x.d=1-x.a-x.b-x.c:=by unfold sum at hs;linarith
  obtain ⟨ha,hb,hc,hd⟩:=h
  unfold F2 squares prod dualProd;rw [ha,hb,hc,hd];unfold quadCharge;rw [hh];ring
theorem magnetic_discriminant {x n:Charges}{r:ℝ}(h:Attractor r x n)(hs:x.sum=1):
    theta n=((8*r^2)^2*(4*x.prod-dualProd x/4))^2:=by
  rw [theta,flux_F2 h hs,flux_product h];ring
theorem physical_branch {x n:Charges}{r:ℝ}(hr:0<r)(hp:x.positive)(hs:x.sum=1)
    (ha:Attractor r x n)(hn:n.prod<0):
    F2 n+Real.sqrt (theta n)=2*(horizonScale 1 r x)^2 := by
  have hP:0<x.prod:=by obtain ⟨a,b,c,d⟩:=hp;unfold prod;positivity
  have hQ:dualProd x<0:=by
    rw [flux_product ha] at hn
    exact neg_of_mul_neg_right hn (by positivity)
  have hh:0<4*x.prod-dualProd x/4:=by linarith
  rw [magnetic_discriminant ha hs,Real.sqrt_sq (mul_nonneg (sq_nonneg _) hh.le),
    flux_F2 ha hs]
  unfold horizonScale kahler
  simp only [mul_pow,Real.sq_sqrt hP.le];ring
theorem charge_only_entropy {x n:Charges}{r:ℝ}(hr:0<r)(hp:x.positive)(hs:x.sum=1)
    (ha:Attractor r x n)(hn:n.prod<0)(G Lads:ℝ):
    entropy G Lads r x=Real.pi*Lads^2/G/Real.sqrt 2*Real.sqrt (F2 n+Real.sqrt (theta n)) := by
  rw [physical_branch hr hp hs ha hn,Real.sqrt_mul (by norm_num:(0:ℝ)≤2),
    Real.sqrt_sq (show 0≤horizonScale 1 r x by unfold horizonScale kahler;positivity),horizon_entropy]
  unfold horizonScale kahler;field_simp [show Real.sqrt (2:ℝ)≠0 by positivity] <;>ring
#print axioms magnetic_discriminant
#print axioms charge_only_entropy
end AdS4CFT3.Twisted
