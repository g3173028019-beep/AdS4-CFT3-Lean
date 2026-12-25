import AdS4CFT3.HydroElectricRNBoundaryFluidWard
/-!
# Exact expanding representative of the first-gradient RN scalar sector

The isotropic ideal expansion is obtained in the boundary conformal
representative −dt²+a(t)² dx². Use R=a(t)r and dV=dt/a(t) in a static
charged brane. For a(t)=exp(wt) this is an actual coordinate chart,
regular at the future horizon, with arbitrary signed expansion rate.
The first derivative at w=0 isolates the hydrodynamic scalar gradient;
claims about that derivative do not discard the nonzero O(w²) boundary
curvature of the exact representative.
-/
noncomputable section
set_option maxHeartbeats 320000
open Real Matrix Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Scalar
open AdS4CFT3.Graviton

def scale (w t:ℝ):ℝ:=Real.exp (w*t)
def clock (w t:ℝ):ℝ:=∫s in (0:ℝ)..t,1/scale w s
def mass (m w t:ℝ):ℝ:=m/(scale w t)^3
def charge (n w t:ℝ):ℝ:=n/(scale w t)^2
def horizon (h w t:ℝ):ℝ:=h/scale w t
def lapse (m n r:ℝ):ℝ:=r^2-m/r+n^2/(4*r^2)
def black (m n w t r:ℝ):ℝ:=lapse (mass m w t) (charge n w t) r-2*w*r

theorem scale_pos (w t:ℝ):0<scale w t:=Real.exp_pos _
@[simp] theorem scale_origin (w:ℝ):scale w 0=1:=by simp [scale]

theorem scale_d (w t:ℝ):HasDerivAt (scale w) (w*scale w t) t := by
  apply (((hasDerivAt_id' t).const_mul w).exp).congr_deriv;unfold scale;ring

theorem clock_d (w t:ℝ):HasDerivAt (clock w) (1/scale w t) t := by
  have c:Continuous (fun x:ℝ=>1/scale w x):=continuous_const.div
    (continuous_iff_continuousAt.mpr fun x=>(scale_d w x).continuousAt) (fun x=>(scale_pos w x).ne')
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem time_monotone (w:ℝ):StrictMono (clock w):=strictMono_of_deriv_pos (fun t=>by
  rw [(clock_d w t).deriv];exact one_div_pos.mpr (scale_pos w t))

theorem dilution (m n h w t:ℝ) :
    HasDerivAt (mass m w) (-3*w*mass m w t) t ∧
    HasDerivAt (charge n w) (-2*w*charge n w t) t ∧
    HasDerivAt (horizon h w) (-w*horizon h w t) t := by
  have s:=scale_d w t;have sp:=(scale_pos w t).ne'
  refine ⟨?_,?_,?_⟩
  · apply ((hasDerivAt_const t m).fun_div (s.fun_pow 3) (pow_ne_zero 3 sp)).congr_deriv
    unfold mass;field_simp [sp] <;>ring
  · apply ((hasDerivAt_const t n).fun_div (s.fun_pow 2) (pow_ne_zero 2 sp)).congr_deriv
    unfold charge;field_simp [sp] <;>ring
  · apply ((hasDerivAt_const t h).fun_div s sp).congr_deriv
    unfold horizon;field_simp [sp] <;>ring

def ef (U R:ℝ):Matrix I I ℝ:=!![0,1,0,0;1,-U,0,0;0,0,R^2,0;0,0,0,R^2]
def jac (a w r:ℝ):Matrix I I ℝ:=!![a,w*a*r,0,0;0,1/a,0,0;0,0,1,0;0,0,0,1]
def restMetric (B S:ℝ):Matrix I I ℝ:=!![0,1,0,0;1,-B,0,0;0,0,S^2,0;0,0,0,S^2]

theorem coordinate_jets (w t r:ℝ):
    HasDerivAt (fun x:ℝ=>scale w t*x) (jac (scale w t) w r 0 0) r ∧
    HasDerivAt (fun s:ℝ=>scale w s*r) (jac (scale w t) w r 0 1) t ∧
    HasDerivAt (clock w) (jac (scale w t) w r 1 1) t := by
  refine ⟨?_,?_,clock_d w t⟩
  · simpa [jac] using (hasDerivAt_id' r).const_mul (scale w t)
  · exact (scale_d w t).mul_const r

theorem jacobian_det {a:ℝ} (ap:a≠0) (w r:ℝ):(jac a w r).det=1 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [jac,Matrix.det_fin_three,Fin.sum_univ_four,Matrix.submatrix_apply,Fin.succAbove]
  field_simp [ap]

theorem metric_pullback {r:ℝ} (rp:0<r) (m n w t:ℝ) :
    let a:=scale w t;let J:=jac a w r
    J.transpose*ef (lapse m n (a*r)) (a*r)*J=
      restMetric (black m n w t r) (a*r) := by
  dsimp only;have sp:=(scale_pos w t).ne'
  ext i k;fin_cases i <;>fin_cases k <;>
    norm_num [jac,ef,restMetric,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four,black,lapse,mass,charge] <;>
    field_simp [sp,rp.ne'] <;>ring

def strength (f:ℝ):Matrix I I ℝ:=!![0,f,0,0;-f,0,0,0;0,0,0,0;0,0,0,0]

theorem maxwell_pullback {r:ℝ} (rp:0<r) (n w t:ℝ):
    let a:=scale w t;let J:=jac a w r
    J.transpose*strength (n/(a*r)^2)*J=strength (charge n w t/r^2) := by
  dsimp only;have sp:=(scale_pos w t).ne'
  ext i k;fin_cases i <;>fin_cases k <;>
    norm_num [jac,strength,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four,charge] <;>
    field_simp [sp,rp.ne'] <;>ring

theorem advected_horizon {h:ℝ} (hp:0<h) (q w t:ℝ) :
    let hₜ:=horizon h w t
    black ((1+q^2)*h^3) (2*q*h^2) w t hₜ+2*w*hₜ=0 ∧
    4*Real.pi*(scale w t*hₜ)^2=4*Real.pi*h^2 := by
  have sp:=(scale_pos w t).ne'
  dsimp only;unfold black horizon lapse mass charge;constructor <;>field_simp [sp,hp.ne'] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Scalar
