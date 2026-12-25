import AdS4CFT3.HydroElectricRNVectorCoupledODE
import AdS4CFT3.HydroElectricRNStandardTensorEinstein
/-!
# True areal-radius Einstein and Maxwell vector solutions

At fixed pressure take one unit density gradient. The dimensional gauge
potential is b=A(h/r)/h². Its accompanying normalizable boost-frame
correction is H=r² j, j=2q J(h/r)/h³. Both differentiated functions below
are the actual profiles, not names for independent jet coefficients.
-/
noncomputable section
set_option maxHeartbeats 335000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Physical

def b (q h r:ℝ):ℝ:=A (q^2) (h/r)/h^2
def j (q h r:ℝ):ℝ:=2*q/h^3*drag (q^2) (h/r)
def H (q h r:ℝ):ℝ:=r^2*j q h r
def number (q h:ℝ):ℝ:=2*q*h^2
def diffusion (q h:ℝ):ℝ:=absorption (q^2)/h

theorem comp_slab {h r:ℝ} (hp:0<h) (hr:h≤r):h/r∈Icc (0:ℝ) 1 :=
  ⟨(div_pos hp (hp.trans_le hr)).le,(div_le_one (hp.trans_le hr)).mpr hr⟩

theorem comp_deriv {r:ℝ} (rn:r≠0) (h:ℝ) :
    HasDerivAt (fun x:ℝ=>h/x) (-h/r^2) r := by
  apply ((hasDerivAt_const r h).fun_div (hasDerivAt_id' r) rn).congr_deriv;ring

theorem electric_derivative {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h≤r) :
    HasDerivAt (b q h) (-deriv (A (q^2)) (h/r)/(h*r^2)) r := by
  have c:=gauge_derivative (sq_nonneg q) hot (comp_slab hp hr)
  apply ((c.comp r (comp_deriv (hp.trans_le hr).ne' h)).div_const (h^2)).congr_deriv
  rw [c.deriv];field_simp [hp.ne',(hp.trans_le hr).ne'] <;> ring

theorem landau_flux {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h≤r) :
    HasDerivAt (j q h) (-(number q h)*b q h r/r^4) r := by
  have c:=shift_derivative (sq_nonneg q) hot (h/r)
  apply ((c.comp r (comp_deriv (hp.trans_le hr).ne' h)).const_mul (2*q/h^3)).congr_deriv
  unfold number b;field_simp [hp.ne',(hp.trans_le hr).ne'] <;> ring

theorem metric_derivative {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h≤r) :
    HasDerivAt (H q h) (2*r*j q h r-number q h*b q h r/r^2) r := by
  apply (((hasDerivAt_id' r).fun_pow 2).fun_mul (landau_flux hot hp hr)).congr_deriv
  field_simp [(hp.trans_le hr).ne'] <;> ring

theorem landau_first_integral {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h≤r) :
    r^2*deriv (H q h) r-2*r*H q h r+number q h*b q h r=0 := by
  rw [(metric_derivative hot hp hr).deriv];unfold H;field_simp [(hp.trans_le hr).ne'] <;> ring

theorem twice_metric {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h<r):
    DifferentiableAt ℝ (deriv (H q h)) r := by
  have e: DifferentiableAt ℝ (fun x:ℝ=>2*x*j q h x-number q h*b q h x/x^2) r:=by
    apply DifferentiableAt.fun_sub
    · exact ((differentiableAt_id.const_mul 2).fun_mul (landau_flux hot hp hr.le).differentiableAt)
    · exact ((electric_derivative hot hp hr.le).differentiableAt.const_mul _).fun_div
        (differentiableAt_id.fun_pow 2) (pow_ne_zero 2 (hp.trans hr).ne')
  apply e.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx;exact (metric_derivative hot hp hx.le).deriv

theorem einstein_residual {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h<r):
    r^2*deriv (deriv (H q h)) r-2*H q h r+number q h*deriv (b q h) r=0 := by
  have X:=hasDerivAt_id' r
  have F:HasDerivAt (H q h) (deriv (H q h) r) r:=(metric_derivative hot hp hr.le).differentiableAt.hasDerivAt
  have D:HasDerivAt (deriv (H q h)) _ r:=(twice_metric hot hp hr).hasDerivAt
  have E:HasDerivAt (b q h) (deriv (b q h) r) r:=(electric_derivative hot hp hr.le).differentiableAt.hasDerivAt
  have W:=((((X.fun_pow 2).fun_mul D).fun_sub ((X.const_mul 2).fun_mul F)).fun_add (E.const_mul (number q h)))
  have zero:HasDerivAt (fun x:ℝ=>x^2*deriv (H q h) x-2*x*H q h x+number q h*b q h x) 0 r:=by
    apply (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with x hx;exact landau_first_integral hot hp hx.le
  have u:=W.unique zero
  change 2*r^(2-1)*1*deriv (H q h) r+r^2*deriv (deriv (H q h)) r-
    (2*1*H q h r+2*r*deriv (H q h) r)+number q h*deriv (b q h) r=0 at u
  linear_combination u

/-- Measured density gradient response is the same at the timelike UV
cutoff, on an arbitrary exterior slice and at the future horizon. -/
theorem constant_maxwell {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h≤r):
    Equation.background (q^2) h r*deriv (b q h) r+
      number q h*H q h r/r^2+1/r=diffusion q h:= by
  have g:=conserved_through_horizon (sq_nonneg q) hot (comp_slab hp hr)
  rw [(electric_derivative hot hp hr).deriv]
  calc _=gauss (q^2) (h/r)/h:=by
         unfold Equation.background number H j gauss radialGauge
         field_simp [hp.ne',(hp.trans_le hr).ne'] <;> ring
       _=diffusion q h:=by rw [g];rfl

theorem diffusion_value (q:ℝ) {h:ℝ} (hp:0<h):
    diffusion q h=(3+q^2)/(3*(1+q^2)*h) ∧ 0<diffusion q h := by
  unfold diffusion;rw [finite_flux_weight (sq_nonneg q)]
  constructor
  · field_simp [hp.ne',show 1+q^2≠0 by positivity]
  · positivity

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Physical
