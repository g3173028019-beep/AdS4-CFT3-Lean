import AdS4CFT3.RenyiCurvature
/-! Four-dimensional Lorentzian domain wall with flat three-dimensional
slices, dr²+e^(2A(r))η_ab dx^a dx^b. Compute Ricci from the same coordinate
Christoffel contraction used for the black-hole branches. -/
noncomputable section
namespace AdS4CFT3.DomainWall
open Real AdS4CFT3.Graviton
def sign (i:I):ℝ:=if i=1 then -1 else 1
def grid (w a b:ℝ)(i:I):Grid:=
  if i=0 then ⟨1,0,0,0,0,0,0⟩ else
    ⟨sign i*w,sign i*(2*a*w),0,sign i*((2*b+4*a^2)*w),0,0,0⟩
def mixedRic (G:I→Grid)(i:I):ℝ:=ricci G i i/(G i).v

set_option maxHeartbeats 650000 in
theorem domain_ricci (w a b:ℝ)(hw:w≠0):
    mixedRic (grid w a b) 0= -3*(b+a^2) ∧
    mixedRic (grid w a b) 1= -(b+3*a^2) ∧
    mixedRic (grid w a b) 2= -(b+3*a^2) ∧
    mixedRic (grid w a b) 3= -(b+3*a^2):=by
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [mixedRic,ricci,Fin.sum_univ_four,dGamma,gamma,dnum,num,grid,sign,Graviton.d,dd] <;>
    field_simp [hw] <;>ring

theorem null_curvature (w a b:ℝ)(hw:w≠0):
    mixedRic (grid w a b) 0-mixedRic (grid w a b) 1= -2*b:=by
  obtain ⟨r,t,_,_⟩:=domain_ricci w a b hw
  rw [r,t];ring

theorem warp_jet {A:ℝ→ℝ}{r a:ℝ}(h:HasDerivAt A a r):
    HasDerivAt (fun r=>exp (2*A r)) (2*a*exp (2*A r)) r:=
  by simpa only [mul_comm] using (h.const_mul 2).exp

#print axioms domain_ricci
#print axioms null_curvature
end AdS4CFT3.DomainWall
