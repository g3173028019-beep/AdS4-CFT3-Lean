import AdS4CFT3.HydroElectricRNEquilibriumCutoff
/-!
# Mechanical stress versus thermodynamic pressure of the dyonic brane

Units 16πG=L=g₄²=1. The planar radial coordinate is r, with horizon h.
The magnetic field B is the boundary field strength, not a second
electric chemical potential. It appears in the norm of the bulk flux
and in the grand-potential work term. This difference has observable
consequences even in the spatially homogeneous state.
-/
noncomputable section
set_option maxHeartbeats 310000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium

def normCharge (n b:ℝ):ℝ:=Real.sqrt (n^2+b^2)
def mass (h n b:ℝ):ℝ:=h^3+(n^2+b^2)/(4*h)
def black (h n b r:ℝ):ℝ:=r^2-mass h n b/r+(n^2+b^2)/(4*r^2)
def temperature (h n b:ℝ):ℝ:=(3*h-(n^2+b^2)/(4*h^3))/(4*Real.pi)
def entropy (h:ℝ):ℝ:=4*Real.pi*h^2
def chemical (h n:ℝ):ℝ:=n/h
def magnetization (h b:ℝ):ℝ:= -b/h
def energy (h n b:ℝ):ℝ:=2*mass h n b
def pressure (h n b:ℝ):ℝ:=h^3+(n^2-3*b^2)/(4*h)
def stress (h n b:ℝ):ℝ:=mass h n b

theorem fixed_horizon {h:ℝ} (hp:0<h) (n b:ℝ):
    black h n b h=0 ∧ HasDerivAt (black h n b) (4*Real.pi*temperature h n b) h:=by
  refine ⟨?_,?_⟩
  · unfold black mass;field_simp [hp.ne'] <;>ring
  · have R:=hasDerivAt_id' h
    have d:=((R.fun_pow 2).fun_sub ((hasDerivAt_const h (mass h n b)).fun_div R hp.ne')).fun_add
      ((hasDerivAt_const h (n^2+b^2)).fun_div ((R.fun_pow 2).const_mul (4:ℝ)) (by positivity))
    apply d.congr_deriv;unfold temperature mass;field_simp [hp.ne',Real.pi_ne_zero] <;>ring

theorem exterior_constraint {h r:ℝ} (rp:0<r) (n b:ℝ):
    HasDerivAt (fun x=>x*black h n b x) (3*r^2-(n^2+b^2)/(4*r^2)) r:=by
  have D:=(((hasDerivAt_id' r).fun_pow 3).sub_const (mass h n b)).fun_add
    ((hasDerivAt_const r (n^2+b^2)).fun_div ((hasDerivAt_id' r).const_mul (4:ℝ)) (by positivity))
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · field_simp [rp.ne'] <;>ring
  · filter_upwards [Ioi_mem_nhds rp] with x xp
    change x*black h n b x=x^3-mass h n b+(n^2+b^2)/(4*x)
    unfold black;field_simp [(show 0<x from xp).ne'] <;>ring

theorem actual_cutoff (h n b:ℝ):
    Tendsto (Equilibrium.energy (mass h n b) (normCharge n b)) (𝓝[>] (0:ℝ)) (𝓝 (energy h n b)) ∧
    Tendsto (Equilibrium.pressure (mass h n b) (normCharge n b)) (𝓝[>] (0:ℝ)) (𝓝 (stress h n b)):=
  Equilibrium.cutoff_limit .. 

theorem physical_lapse {h r:ℝ} (rp:0<r) (n b:ℝ):
    r^2*Equilibrium.f (mass h n b) (normCharge n b) (1/r)=black h n b r:=by
  unfold black Equilibrium.f normCharge;rw [Real.sq_sqrt (add_nonneg (sq_nonneg n) (sq_nonneg b))]
  field_simp [rp.ne'] <;>ring

theorem grand_and_mechanical {h:ℝ} (hp:0<h) (n b:ℝ):
    pressure h n b=temperature h n b*entropy h+chemical h n*n-energy h n b ∧
    stress h n b=pressure h n b-magnetization h b*b ∧
    energy h n b=2*(pressure h n b-magnetization h b*b):=by
  simp only [pressure,temperature,entropy,chemical,energy,stress,mass,magnetization]
  constructor
  · field_simp [hp.ne',Real.pi_ne_zero] <;>ring
  · constructor <;>field_simp [hp.ne'] <;>ring

theorem dyonic_first_law {h n b:ℝ→ℝ} {z dh dn db:ℝ} (H:HasDerivAt h dh z)
    (N:HasDerivAt n dn z) (B:HasDerivAt b db z) (hp:0<h z):
    HasDerivAt (fun t=>energy (h t) (n t) (b t))
      (temperature (h z) (n z) (b z)*(8*Real.pi*h z*dh)+chemical (h z) (n z)*dn-magnetization (h z) (b z)*db) z:=by
  have J:=((H.fun_pow 3).fun_add (((N.fun_pow 2).fun_add (B.fun_pow 2)).fun_div (H.const_mul (4:ℝ)) (by positivity))).const_mul (2:ℝ)
  apply J.congr_deriv;unfold temperature chemical magnetization
  field_simp [hp.ne',Real.pi_ne_zero] <;>ring

theorem gibbs_duhem {h n b:ℝ→ℝ} {z dh dn db:ℝ} (H:HasDerivAt h dh z)
    (N:HasDerivAt n dn z) (B:HasDerivAt b db z) (hp:0<h z):
    let T:=fun t=>temperature (h t) (n t) (b t)
    let μ:=fun t=>chemical (h t) (n t)
    HasDerivAt (fun t=>pressure (h t) (n t) (b t))
      (entropy (h z)*deriv T z+n z*deriv μ z+magnetization (h z) (b z)*db) z:=by
  let T:=fun t=>temperature (h t) (n t) (b t)
  let M:=fun t=>chemical (h t) (n t);let E:=fun t=>energy (h t) (n t) (b t)
  have hd:=H.differentiableAt;have nd:=N.differentiableAt;have bd:=B.differentiableAt
  have td:DifferentiableAt ℝ T z:=
    ((hd.const_mul 3).sub (((nd.pow 2).add (bd.pow 2)).div ((hd.pow 3).const_mul 4)
      (show (4:ℝ)*(h z)^3≠0 by positivity))).div_const (4*Real.pi)
  have md:DifferentiableAt ℝ M z:=N.differentiableAt.div H.differentiableAt hp.ne'
  have sd:HasDerivAt (fun t=>entropy (h t)) (8*Real.pi*h z*dh) z:=by
    apply ((H.fun_pow 2).const_mul (4*Real.pi)).congr_deriv;ring
  have d:=(td.hasDerivAt.fun_mul sd).fun_add (md.hasDerivAt.fun_mul N)
  apply ((d.fun_sub (dyonic_first_law H N B hp)).congr_of_eventuallyEq ?_).congr_deriv
  · dsimp only [T,M];ring
  · filter_upwards [H.continuousAt.eventually (Ioi_mem_nhds hp)] with t ht using (grand_and_mechanical ht (n t) (b t)).1

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
