import AdS4CFT3.ThermalHairBaldBFSeriesOriginalKG
import AdS4CFT3.ThermalHairSchwarzBFRealPhysicalEndpoints

/-!
# Explicit actual Robin-growing scalar modes at every positive harmonic

The unit-radius nonextremal hyperbolic black hole admits a real,
future-regular scalar-only mode at any z>0 in a positive angular
harmonic, with the real Robin coupling selected by its exact BF
ratio β/α. The canonical coefficient α>0 and finite response are
derived from the positive zero-balanced series, including both
strong physical scalar traces. No external hypergeometric connection
data is imposed. This theorem constructs the mode at its own mixed
coupling; a fixed coupling's range and uniqueness are separate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

def originalNormalReading (lam z r : ℝ):=
  r*sqrt r*((3/2)*scalarField lam z r+scalarNormal lam z r/(r*RealWeyl.f 1 r))

theorem exact_physical_finite_part {lam z μ : ℝ} (lp : 0<lam) (zp : 0≤z) (mp : 0<μ):
    Tendsto (fun r=>r*sqrt r*scalarField lam z r-α lam z*log (r/μ)) atTop (𝓝 (β lam z μ)):=by
  have P:=physical_BF_trace lp zp mp
  apply P.finite.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r h
  rw [inverse_scalar_field h];ring

theorem physical_normal_remainder {lam z μ : ℝ} (lp : 0<lam) (zp : 0≤z) (mp : 0<μ):
    Tendsto (fun r=>log (r/μ)*(originalNormalReading lam z r-α lam z)) atTop (𝓝 0):=by
  let a:=α lam z
  let L:=fun r : ℝ=>log (r/μ)
  let S:=fun r : ℝ=>RealWeyl.f 1 r/r^2
  have T:=physical_BF_trace lp zp mp
  have g:=RealWeyl.speed_relative_limit 1
  have e:=RealWeyl.logarithmic_speed_tail mp 1
  have j:=((T.normal.sub (e.mul_const a))).div g one_ne_zero
  have J:Tendsto (fun r=>(L r*(momentum lam z r-a)-L r*(S r-1)*a)/S r) atTop (𝓝 0):=by
    change Tendsto (fun r=>(log (r/μ)*(momentum lam z r-α lam z)-log (r/μ)*(RealWeyl.f 1 r/r^2-1)*α lam z)/(RealWeyl.f 1 r/r^2)) atTop (𝓝 _) at j
    simpa [L,S,a] using j
  apply J.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r h
  have rp:0<r:=by linarith
  have f:=RealWeyl.exterior_speed_pos (R:=1) (by norm_num) (by norm_num) h
  dsimp [originalNormalReading,L,S,a];rw [actual_scalar_normal_reading h]
  field_simp [rp.ne',f.ne'] <;> ring

def physicalRobinCoupling (lam z μ : ℝ):=β lam z μ/α lam z

theorem physical_master_source_positive {lam z : ℝ} (lp : 0<lam) (zp : 0≤z):
    0<α lam z:=mul_pos (by norm_num) (logCoefficient_positive (physical_params lp zp).1 (physical_params lp zp).2)

theorem complete_real_growth {lam z μ : ℝ} (lp : 0<lam) (zp : 0<z) (mp : 0<μ):
    (∀r>1,HasDerivAt (scalarField lam z) (scalarNormal lam z r/(r^2*RealWeyl.f 1 r)) r ∧
      HasDerivAt (scalarNormal lam z) ((z^2*r^2/RealWeyl.f 1 r+lam-9*r^2/4)*scalarField lam z r) r ∧
      0<scalarField lam z r ∧ HasDerivAt optical (1/RealWeyl.f 1 r) r ∧
      scalarField lam z r=clock z r*regularScalar lam z r ∧
      scalarNormal lam z r=r^2*clock z r*(RealWeyl.f 1 r*deriv (regularScalar lam z) r+z*regularScalar lam z r)) ∧
    Tendsto (regularScalar lam z) (𝓝[>]1) (𝓝 (2^z)) ∧
    Tendsto (deriv (regularScalar lam z)) (𝓝[>]1) (𝓝 (deriv (regularScalar lam z) 1)) ∧
    Tendsto (fun r=>r*sqrt r*scalarField lam z r-α lam z*log (r/μ)) atTop (𝓝 (β lam z μ)) ∧
    Tendsto (fun r=>log (r/μ)*(originalNormalReading lam z r-α lam z)) atTop (𝓝 0) ∧
    physicalRobinCoupling lam z μ*α lam z-β lam z μ=0 ∧ 0<α lam z :=by
  have H:=actual_regular_tip lp zp.le
  have a:=physical_master_source_positive lp zp.le
  refine ⟨?_,H.1,H.2,exact_physical_finite_part lp zp.le mp,physical_normal_remainder lp zp.le mp,?_,a⟩
  · intro r h
    have rp:0<r:=by linarith
    have e:0<scalarField lam z r:=div_pos (actual_branch_positive lp zp.le r h).1 (mul_pos rp (sqrt_pos.mpr rp))
    exact ⟨physical_scalar_first_row lp zp.le h,physical_scalar_second_row lp zp.le h,e,actual_clock_jet h,
      actual_regular_factor h lam z,actual_advanced_normal lp zp.le h⟩
  · dsimp [physicalRobinCoupling];field_simp [a.ne'] <;> ring

#print axioms complete_real_growth
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
