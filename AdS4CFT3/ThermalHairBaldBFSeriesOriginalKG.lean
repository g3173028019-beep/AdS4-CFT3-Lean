import AdS4CFT3.ThermalHairBaldBFSeriesFutureRegularity
import AdS4CFT3.ThermalHairBaldBFSeriesBoundaryMaster

/-!
# Reconstruct the full original BF scalar mode and its advanced normal

The canonical Y,P pair is inverted to the ordinary scalar φ and
canonical KG normal π of the actual hyperbolic Schwarzschild
background. The exact equations and the future-regular advanced
normal derivative are verified for every positive harmonic and
nonnegative real growth exponent. Metric perturbations consistently
vanish on this bald background.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

def scalarNormal (lam z r : ℝ):=
  r*sqrt r*momentum lam z r-(3/2)*r*RealWeyl.f 1 r*scalarField lam z r

theorem radius_weight_jet {r : ℝ} (rp : 0<r):
    HasDerivAt (fun t : ℝ=>t*sqrt t) (3/2*sqrt r) r:=by
  have p:=sqrt_pos.mpr rp
  apply ((hasDerivAt_id' r).fun_mul (Real.hasDerivAt_sqrt rp.ne')).congr_deriv
  field_simp [p.ne'];nlinarith [sq_sqrt rp.le]

theorem inverse_scalar_field {lam z r : ℝ} (hr : 1<r):
    field lam z r=r*sqrt r*scalarField lam z r:=by
  have p:0<r:=by linarith
  dsimp [scalarField];field_simp [p.ne',(sqrt_pos.mpr p).ne']

theorem physical_scalar_first_row {lam z r : ℝ} (lp : 0<lam) (zp : 0≤z) (hr : 1<r):
    HasDerivAt (scalarField lam z) (scalarNormal lam z r/(r^2*RealWeyl.f 1 r)) r:=by
  have rp:0<r:=by linarith
  have f:=RealWeyl.exterior_speed_pos (R:=1) (by norm_num) (by norm_num) hr
  have t:=sqrt_pos.mpr rp
  have J:=((actual_scalar_mode lp zp).y r hr).fun_div (radius_weight_jet rp) (mul_ne_zero rp.ne' t.ne')
  apply J.congr_deriv
  dsimp [scalarNormal,RealWeyl.kinetic];rw [inverse_scalar_field hr]
  field_simp [rp.ne',f.ne',t.ne'];ring_nf;rw [sq_sqrt rp.le];ring

theorem physical_scalar_second_row {lam z r : ℝ} (lp : 0<lam) (zp : 0≤z) (hr : 1<r):
    HasDerivAt (scalarNormal lam z) ((z^2*r^2/RealWeyl.f 1 r+lam-9*r^2/4)*scalarField lam z r) r:=by
  have rp:0<r:=by linarith
  have fp:=RealWeyl.exterior_speed_pos (R:=1) (by norm_num) (by norm_num) hr
  have t:=sqrt_pos.mpr rp
  have A:HasDerivAt (RealWeyl.f 1) (2*r) r:=by
    have e:RealWeyl.f 1=(fun x : ℝ=>x^2-1):=by funext x;simp [RealWeyl.f]
    rw [e];apply (((hasDerivAt_id' r).fun_pow 2).sub_const 1).congr_deriv;ring
  have J:=(radius_weight_jet rp).fun_mul ((actual_scalar_mode lp zp).p r hr)
  have K:=(((hasDerivAt_id' r).fun_mul A).fun_mul (physical_scalar_first_row lp zp hr)).const_mul (3/2:ℝ)
  convert J.fun_sub K using 1
  · funext t;dsimp [scalarNormal];ring
  · dsimp [scalarNormal,RealWeyl.potential,RealWeyl.angular]
    rw [inverse_scalar_field hr]
    field_simp [rp.ne',fp.ne',t.ne']
    dsimp [RealWeyl.f];ring_nf;rw [sq_sqrt rp.le];ring

theorem clock_growth_jet {z r : ℝ} (hr : 1<r):
    HasDerivAt (clock z) (z/RealWeyl.f 1 r*clock z r) r:=by
  apply (((actual_clock_jet hr).const_mul z).exp).congr_deriv
  dsimp [clock];ring

theorem physical_advanced_derivative {lam z r : ℝ} (lp : 0<lam) (zp : 0≤z) (hr : 1<r):
    HasDerivAt (scalarField lam z)
      (clock z r*(z/RealWeyl.f 1 r*regularScalar lam z r+deriv (regularScalar lam z) r)) r:=by
  have f:=RealWeyl.exterior_speed_pos (R:=1) (by norm_num) (by norm_num) hr
  have p:0<r:=by linarith
  have x:=coordinate_range hr
  have sg:ContDiffAt ℝ 1 (regularScalar lam z) r:=by
    have id:ContDiffAt ℝ 1 (fun t : ℝ=>t) r:=contDiffAt_id
    have coord:ContDiffAt ℝ 1 coordinate r:=by unfold coordinate;fun_prop (disch:=exact p.ne')
    have frac:ContDiffAt ℝ 1 (fun t : ℝ=>(t+1)/t) r:=by fun_prop (disch:=exact p.ne')
    have pow:=frac.rpow_const_of_ne (p:=z) (div_ne_zero (by linarith : r+1≠0) p.ne')
    have den:=id.mul (id.sqrt p.ne')
    unfold regularScalar
    exact (pow.div den (mul_ne_zero p.ne' (sqrt_pos.mpr p).ne')).mul
      ((raw_contDiffAt lp zp (by simpa [abs_of_pos x.1] using x.2)).comp r coord)
  have j:=((clock_growth_jet (z:=z) hr).fun_mul (sg.differentiableAt one_ne_zero).hasDerivAt)
  have J:HasDerivAt (fun t=>clock z t*regularScalar lam z t)
      (clock z r*(z/RealWeyl.f 1 r*regularScalar lam z r+deriv (regularScalar lam z) r)) r:=
    j.congr_deriv (by ring)
  apply J.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t h using (actual_regular_factor h lam z)

theorem actual_advanced_normal {lam z r : ℝ} (lp : 0<lam) (zp : 0≤z) (hr : 1<r):
    scalarNormal lam z r=r^2*clock z r*(RealWeyl.f 1 r*deriv (regularScalar lam z) r+z*regularScalar lam z r):=by
  have e:=(physical_scalar_first_row lp zp hr).unique (physical_advanced_derivative lp zp hr)
  have f:=RealWeyl.exterior_speed_pos (R:=1) (by norm_num) (by norm_num) hr
  have r0:r≠0:=by linarith
  have E:=(div_eq_iff (mul_ne_zero (pow_ne_zero 2 r0) f.ne')).mp e
  linear_combination (norm:=field_simp [r0,f.ne'] <;> ring) E

theorem actual_scalar_normal_reading {lam z r : ℝ} (hr : 1<r):
    r*sqrt r*((3/2)*scalarField lam z r+scalarNormal lam z r/(r*RealWeyl.f 1 r))=
      r^2/RealWeyl.f 1 r*momentum lam z r:=by
  have rp:0<r:=by linarith
  have f:=RealWeyl.exterior_speed_pos (R:=1) (by norm_num) (by norm_num) hr
  dsimp [scalarNormal];field_simp [rp.ne',f.ne']
  ring_nf;rw [sq_sqrt rp.le];ring

#print axioms physical_scalar_first_row
#print axioms physical_scalar_second_row
#print axioms actual_advanced_normal
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
