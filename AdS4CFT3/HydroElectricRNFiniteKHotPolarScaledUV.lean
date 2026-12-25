import AdS4CFT3.HydroElectricRNFiniteKHotDyonicFullClosed
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalScaledUV
/-!
# True common-normalization hot longitudinal boundary traces
The physical gauge and full Maxwell density are divided by μ,
not by a separately chosen canonical master convention. The actual
one-sided boundary values are obtained from the genuine invariant
radial fields with their full a-dependent metric contact.
-/
noncomputable section
set_option maxHeartbeats 500000
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open Polar Polar.ComponentCompat ExtremalAxial

def hotChargeReadout (F:PhysicalFamily) (M:MetricSources) (N:NormalCoefficients):ℂ:=
  N.a_t-(F.a:ℂ)/(F.μ:ℂ)*M.yy+(F.a:ℂ)/(2*(F.μ:ℂ))*M.tt

def hotScaledLongElectric (F:PhysicalFamily) (s:ℂ)
    (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  F.spatialWave*((physicalEFInput F s ψ ψd v vd).output u).gaugeV/(F.μ:ℂ)

def hotScaledLongCurrent (F:PhysicalFamily) (s:ℂ)
    (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  actualEFDensity F s ψ ψd v vd u 1 2/(F.μ:ℂ)

def hotScaledLongDensity (F:PhysicalFamily) (s:ℂ)
    (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  -actualEFDensity F s ψ ψd v vd u 0 1/(F.μ:ℂ)

lemma hot_actual_long_gaugeV_limit_of_cont (F:PhysicalFamily) {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (Y:ContinuousOn ψ (Ico 0 1)) (DY:ContinuousOn ψd (Ico 0 1))
    (V:ContinuousOn v (Ico 0 1)) (DV:ContinuousOn vd (Ico 0 1))
    {h z:ℂ} {M:MetricSources} {N:NormalCoefficients}
    (B:CoupledUV F.a F.K F.μ s h z M N ψ ψd v vd):
    Tendsto (fun u=>((physicalEFInput F s ψ ψd v vd).output u).gaugeV)
      (𝓝[>](0:ℝ)) (𝓝 ((F.μ:ℂ)*z/(F.K:ℂ))):=by
  let K:ℂ:=(F.K:ℂ)
  have k0:K≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have q0:(F.q:ℂ)≠0:=ofReal_ne_zero.mpr F.q0
  have E:K=(F.a:ℂ)*(F.q:ℂ)^2:=F.K_eq
  have y: Tendsto (fun u=>ψ u/K) (𝓝[>](0:ℝ)) (𝓝 (ψ 0/K)):=
    (axial_static_uv_cont Y).div_const K
  have d: Tendsto (fun u=>ψd u/K) (𝓝[>](0:ℝ)) (𝓝 (ψd 0/K)):=
    (axial_static_uv_cont DY).div_const K
  have vL:Tendsto (fun u=>v u/K) (𝓝[>](0:ℝ)) (𝓝 (v 0/K)):=
    (axial_static_uv_cont V).div_const K
  have w:Tendsto (fun u=>vd u/K) (𝓝[>](0:ℝ)) (𝓝 (vd 0/K)):=
    (axial_static_uv_cont DV).div_const K
  have x:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have C:ContinuousAt (fun u:ℝ=>(u:ℂ)) 0:=Complex.continuous_ofReal.continuousAt
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have F0:Tendsto (fun u:ℝ=>(f F.a u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv F.a 0).ofReal_comp.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have H:Tendsto (fun u:ℝ=>(invariantDen F.a F.K u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 K):=by
    simpa [K,invariantDen] using (invariantDen_deriv F.a F.K 0).ofReal_comp.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have Hd:Tendsto (fun u:ℝ=>(invariantDenD F.a u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 (c0 F.a:ℂ)):=by
    have T: Tendsto (fun u:ℝ=>(c0 F.a:ℂ)-8*(F.a:ℂ)*(u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 ((c0 F.a:ℂ)-8*(F.a:ℂ)*0)):=
      tendsto_const_nhds.sub (x.const_mul (8*(F.a:ℂ)))
    norm_num at T
    apply T.congr'
    filter_upwards [] with u
    unfold invariantDenD
    push_cast
    ring
  have T:=(((F0.div_const ((F.q:ℂ)^2)).mul
      (((x.mul (((Hd.div H k0).mul y).add d)).add (((x.const_mul 4).mul vL).div H k0)).sub (w.div_const (F.a:ℂ)))).sub
      (((x.mul y).sub (vL.div_const (F.a:ℂ))).const_mul (s/(F.q:ℂ)^2))).sub
      (((x.pow 2).const_mul ((F.a:ℂ)/2)).mul y)
  have e:(1/(F.q:ℂ)^2)*(0*((c0 F.a:ℂ)/K*(ψ 0/K)+ψd 0/K)+4*0*(v 0/K)/K-vd 0/K/(F.a:ℂ))-
      s/(F.q:ℂ)^2*(0*(ψ 0/K)-v 0/K/(F.a:ℂ))-((F.a:ℂ)/2)*0^2*(ψ 0/K)=
      (F.μ:ℂ)*z/K:=by
    have C:vd 0-s*v 0= -K*(F.μ:ℂ)*z:=B.electricSource
    calc
      _ = (s*v 0-vd 0)/((F.a:ℂ)*(F.q:ℂ)^2*K) :=by field_simp [q0,k0,ofReal_ne_zero.mpr F.apos.ne'] <;>ring
      _ = (F.μ:ℂ)*z/K :=by rw [←E,show s*v 0-vd 0=K*(F.μ:ℂ)*z by linear_combination -C]
                           field_simp [k0]
  rw [e] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
  let A:=physicalEFInput F s ψ ψd v vd
  have fd:(A.b u).Hd=(invariantDenD F.a u:ℂ):=(quad_background_coeffs F s ψ ψd v vd U).2.1
  have k:A.K=K:=physical_ef_k F s ψ ψd v vd
  have k':(A.b u).K=K:=k
  have fs:efFrequency (A.b u) F.spatialWave=s:=physical_ef_s F s ψ ψd v vd
  change _=efGaugeV (A.b u) F.spatialWave (A.j u)
  unfold efGaugeV
  rw [fd,fs]
  change _=(f F.a u:ℂ)/(F.q:ℂ)^2*((u:ℂ)*((invariantDenD F.a u:ℂ)/(invariantDen F.a F.K u:ℂ)*(ψ u/K)+ψd u/K)+
    4*(u:ℂ)*(v u/K)/(invariantDen F.a F.K u:ℂ)-vd u/K/(F.a:ℂ))-
    s/(F.q:ℂ)^2*((u:ℂ)*(ψ u/K)-v u/K/(F.a:ℂ))-(F.a:ℂ)*(u:ℂ)^2/2*(ψ u/K)
  simp only [Pi.div_apply]
  ring

theorem actual_hot_scaled_longitudinal_UV (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    {h z:ℂ} {M:MetricSources} {N:NormalCoefficients} (B:CoupledUV F.a F.K F.μ s h z M N ψ ψd v vd):
    Tendsto (hotScaledLongElectric F s ψ ψd v vd) (𝓝[>](0:ℝ)) (𝓝 (F.spatialWave*z/(F.K:ℂ)))∧
    Tendsto (hotScaledLongCurrent F s ψ ψd v vd) (𝓝[>](0:ℝ))
      (𝓝 (-F.spatialWave*s/(F.K:ℂ)*hotChargeReadout F M N))∧
    Tendsto (hotScaledLongDensity F s ψ ψd v vd) (𝓝[>](0:ℝ))
      (𝓝 (-hotChargeReadout F M N)):=by
  have n0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μpos.ne'
  have k0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have v0:v 0= -(F.μ:ℂ)*(F.K:ℂ)*hotChargeReadout F M N:=by
    rw [B.densityReadout]
    unfold hotChargeReadout
    field_simp [n0] <;>ring
  refine ⟨?_,?_,?_⟩
  · have C:=((hot_actual_long_gaugeV_limit_of_cont F (L.psiC.mono Ico_subset_Icc_self)
      (L.psiSlopeC.mono Ico_subset_Icc_self) (L.vC.mono Ico_subset_Icc_self) (L.vSlopeC.mono Ico_subset_Icc_self) B).const_mul F.spatialWave).div_const (F.μ:ℂ)
    have E:F.spatialWave*((F.μ:ℂ)*z/(F.K:ℂ))/(F.μ:ℂ)=F.spatialWave*z/(F.K:ℂ):=by field_simp [n0,k0]
    rw [E] at C
    exact C
  · have C:=((axial_static_uv_cont (L.vC.mono Ico_subset_Icc_self)).const_mul (F.spatialWave*s/(F.K:ℂ)^2)).div_const (F.μ:ℂ)
    rw [v0] at C
    have E:F.spatialWave*s/(F.K:ℂ)^2*(-(F.μ:ℂ)*(F.K:ℂ)*hotChargeReadout F M N)/(F.μ:ℂ)=
      -F.spatialWave*s/(F.K:ℂ)*hotChargeReadout F M N:=by field_simp [n0,k0] <;>ring
    rw [E] at C
    apply C.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    unfold hotScaledLongCurrent
    rw [actualEFDensity_eq F S L U]
    simp [efDensityMatrix]
  · have C:=((axial_static_uv_cont (L.vC.mono Ico_subset_Icc_self)).div_const (F.K:ℂ)).div_const (F.μ:ℂ)
    rw [v0] at C
    have E: (-(F.μ:ℂ)*(F.K:ℂ)*hotChargeReadout F M N)/(F.K:ℂ)/(F.μ:ℂ)=
      -hotChargeReadout F M N:=by field_simp [n0,k0] <;>ring
    rw [E] at C
    apply C.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    unfold hotScaledLongDensity
    rw [actualEFDensity_eq F S L U]
    simp [efDensityMatrix]
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
