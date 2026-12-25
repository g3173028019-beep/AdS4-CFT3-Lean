import AdS4CFT3.ThermalHairPolarDynamicRobinMomentumReadout
import AdS4CFT3.ThermalHairPolarDynamicRobinExtraBoundaryDecay

/-!
# Physical scalar Robin normal at BF scale

Use the physical raw area/normal readout and genuine
frequency-reduced canonical momentum. At the BF cutoff scale the
original diagonal renormalized scalar momentum equals 2γF N
plus four explicit geometric/finite-hair errors. The leading
error has P², and each remaining term has an additional
r^-1/2 decay. This exact decomposition is the appropriate
starting point for a nonzero logarithmic mode.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Complex Real

def realBFWeight (r:ℝ):ℝ:=r*Real.sqrt r

theorem realBFWeight_positive {r:ℝ} (rp:0<r):0<realBFWeight r:=
  mul_pos rp (Real.sqrt_pos_of_pos rp)

theorem realBFWeight_square {r:ℝ} (rp:0<r):(realBFWeight r)^2=r^3:=by
  unfold realBFWeight
  rw [mul_pow,Real.sq_sqrt rp.le]
  ring

theorem realBFWeight_rpow {r:ℝ} (rp:0<r):realBFWeight r=r^(3/2:ℝ):=by
  unfold realBFWeight
  rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add rp,Real.rpow_one,Real.sqrt_eq_rpow]

def rawBFValue (q:Data) (r:ℝ) (u:Quad):ℂ:=
  (realBFWeight r:ℂ)*(u.scalar+(r:ℂ)*originalP r q*u.area)

def rawBFNormal (q:Data) (r:ℝ) (u:Quad):ℂ:=
  (realBFWeight r:ℂ)*((3/2)*(u.scalar+(r:ℂ)*originalP r q*u.area)+
    u.normal/((r:ℂ)*originalS r q))

def scalarKDeviation (q:Data):ℝ:= -4*q.gamma^2*q.F*q.P^2/T q

def scalarRobinNormalError (q:Data) (r:ℝ) (z:ℂ) (u:Quad):ℂ:=
  (scalarKDeviation q:ℂ)*(q.F:ℂ)*(rawBFNormal q r u-(3/2)*rawBFValue q r u)-
  (Kform q:ℂ)*z^2*(2*(q.P:ℂ)/(q.L:ℂ))*(Real.sqrt r:ℂ)⁻¹*u.grav-
  (Dhat q:ℂ)*((r:ℂ)*u.area)*(Real.sqrt r:ℂ)⁻¹-
  (3*q.gamma*q.F*q.P:ℝ)*((r:ℂ)*u.area)*(Real.sqrt r:ℂ)⁻¹

theorem original_BF_normal_scale {r:ℝ} (q:Data) (u:Quad) (rp:0<r) (fp:0<q.F):
    u.normal/(realBFWeight r:ℂ)=(q.F:ℂ)*(rawBFNormal q r u-(3/2)*rawBFValue q r u):=by
  have rn:((r:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have wn:((realBFWeight r:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (realBFWeight_positive rp).ne'
  have fn:((q.F:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr fp.ne'
  have eq:((realBFWeight r:ℝ):ℂ)^2=(r:ℂ)^3:=by exact_mod_cast realBFWeight_square rp
  unfold rawBFNormal rawBFValue originalS
  push_cast
  field_simp [rn,wn,fn]
  ring_nf
  rw [eq] <;> ring

theorem original_BF_main_normal_scale {r:ℝ} (q:Data) (u:Quad) (rp:0<r) (fp:0<q.F):
    (u.normal+(3/2)*(r:ℂ)*originalS r q*(u.scalar+(r:ℂ)*originalP r q*u.area))/
      (realBFWeight r:ℂ)=(q.F:ℂ)*rawBFNormal q r u:=by
  have rn:((r:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have wn:((realBFWeight r:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (realBFWeight_positive rp).ne'
  have fn:((q.F:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr fp.ne'
  have eq:((realBFWeight r:ℝ):ℂ)^2=(r:ℂ)^3:=by exact_mod_cast realBFWeight_square rp
  let V:=u.scalar+(r:ℂ)*originalP r q*u.area
  change (u.normal+(3/2)*(r:ℂ)*originalS r q*V)/(realBFWeight r:ℂ)=_
  unfold rawBFNormal
  change _=(q.F:ℂ)*((realBFWeight r:ℂ)*((3/2)*V+u.normal/((r:ℂ)*originalS r q)))
  unfold originalS
  push_cast
  field_simp [rn,wn,fn]
  ring_nf
  rw [eq] <;> ring

/-- Exact physical scaled normal error. All terms on the right
will be shown small even after multiplication by log(r/mu). -/
theorem scalar_Robin_scaled_readout (r:ℝ) (q:Data) (z:ℂ) (u:Quad)
    (rp:0<r) (fp:0<q.F) (tn:T q≠0) (h:q.rho=(r⁻¹)^2):
    scalarRobinReduced r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam z u/(realBFWeight r:ℂ)=
      (2*q.gamma*q.F:ℝ)*rawBFNormal q r u+scalarRobinNormalError q r z u:=by
  rw [scalar_robin_original_readout]
  have K:=original_formK_deviation r q rp.ne' tn
  have K':formK r q.d (originalS r q) (originalZ r q) (originalP r q)
      q.gamma q.lam-2*(q.gamma:ℂ)=(scalarKDeviation q:ℂ):=K
  simp only [add_div,sub_div]
  rw [K']
  rw [show 2*(q.gamma:ℂ)*(u.normal+(3/2)*(r:ℂ)*originalS r q*
      (u.scalar+(r:ℂ)*originalP r q*u.area))/(realBFWeight r:ℂ)=
      2*(q.gamma:ℂ)*((u.normal+(3/2)*(r:ℂ)*originalS r q*
      (u.scalar+(r:ℂ)*originalP r q*u.area))/(realBFWeight r:ℂ)) by ring,
    original_BF_main_normal_scale q u rp fp]
  rw [show (scalarKDeviation q:ℂ)*u.normal/(realBFWeight r:ℂ)=
    (scalarKDeviation q:ℂ)*(u.normal/(realBFWeight r:ℂ)) by ring,
    original_BF_normal_scale q u rp fp]
  rw [original_formK r q rp.ne',original_normal_frequency_scale r q rp.ne',
    original_formD_scaled r q rp.ne' h tn]
  unfold scalarRobinNormalError realBFWeight originalS originalP
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos rp).ne'] <;> ring

#print axioms scalar_Robin_scaled_readout
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
