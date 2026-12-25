import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalFullResponseMatrix
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFMaxwell
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticEFJets
/-!
# Actual common-normalization longitudinal electric/density UV map

The physical covariant gauge convention is F=μ F_original.
The EF gauge invariant A_v and the genuine densitized F^{ux}
are therefore normalized by μ to obtain the laboratory
electric field and current. Their true one-sided AdS boundary
limits are computed from the actual invariant fields and
the coupled physical UV rows, retaining the metric contact.
No spurious value at u=0 of the algebraically divided
Background.Hd coefficient is used.
-/
noncomputable section
set_option maxHeartbeats 400000
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat ExtremalAxial

def actualScaledLongElectric (F:ExtremePhysicalFamily) (s:ℂ)
    (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  F.k*((extremeEFInput F s ψ ψd v vd).output u).gaugeV/(F.μ:ℂ)

def actualScaledLongCurrent (F:ExtremePhysicalFamily) (s:ℂ)
    (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  extremeEFDensity F s ψ ψd v vd u 1 2/(F.μ:ℂ)

def actualScaledLongDensity (F:ExtremePhysicalFamily) (s:ℂ)
    (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  -extremeEFDensity F s ψ ψd v vd u 0 1/(F.μ:ℂ)

lemma ext_actual_long_gaugeV_limit_of_cont (F:ExtremePhysicalFamily) {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (Y:ContinuousOn ψ (Ico 0 1)) (DY:ContinuousOn ψd (Ico 0 1))
    (V:ContinuousOn v (Ico 0 1)) (DV:ContinuousOn vd (Ico 0 1))
    {h z:ℂ} {M:MetricSources} {N:NormalCoefficients}
    (B:CoupledUV 3 F.K F.μ s h z M N ψ ψd v vd):
    Tendsto (fun u=>((extremeEFInput F s ψ ψd v vd).output u).gaugeV)
      (𝓝[>](0:ℝ)) (𝓝 ((F.μ:ℂ)*z/(F.K:ℂ))):=by
  let K:ℂ:=(F.K:ℂ)
  have k0:K≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have q0:(F.q:ℂ)≠0:=ofReal_ne_zero.mpr F.q0
  have E:K=3*(F.q:ℂ)^2:=F.K_eq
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
  have F0:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).ofReal_comp.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have H:Tendsto (fun u:ℝ=>(invariantDen 3 F.K u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 K):=by
    simpa [K,invariantDen] using (invariantDen_deriv 3 F.K 0).ofReal_comp.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have Hd:Tendsto (fun u:ℝ=>(invariantDenD 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 12):=by
    have T: Tendsto (fun u:ℝ=>12-24*(u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 (12-24*0)):=
      tendsto_const_nhds.sub (x.const_mul (24:ℂ))
    norm_num at T
    apply T.congr'
    filter_upwards [] with u
    unfold invariantDenD c0
    push_cast
    ring
  have T:=(((F0.div_const ((F.q:ℂ)^2)).mul
      (((x.mul (((Hd.div H k0).mul y).add d)).add (((x.const_mul 4).mul vL).div H k0)).sub (w.div_const 3))).sub
      (((x.mul y).sub (vL.div_const 3)).const_mul (s/(F.q:ℂ)^2))).sub
      (((x.pow 2).const_mul (3/2:ℂ)).mul y)
  have e:(1/(F.q:ℂ)^2)*(0*(12/K*(ψ 0/K)+ψd 0/K)+4*0*(v 0/K)/K-vd 0/K/3)-
      s/(F.q:ℂ)^2*(0*(ψ 0/K)-v 0/K/3)-(3/2:ℂ)*0^2*(ψ 0/K)=
      (F.μ:ℂ)*z/K:=by
    have C:vd 0-s*v 0= -K*(F.μ:ℂ)*z:=B.electricSource
    calc
      _ = (s*v 0-vd 0)/(3*(F.q:ℂ)^2*K) :=by field_simp [q0,k0] <;>ring
      _ = (F.μ:ℂ)*z/K :=by rw [←E,show s*v 0-vd 0=K*(F.μ:ℂ)*z by linear_combination -C]
                           field_simp [k0]
  rw [e] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
  let A:=extremeEFInput F s ψ ψd v vd
  have fd:(A.b u).Hd=(invariantDenD 3 u:ℂ):=(extreme_background_coeffs F s ψ ψd v vd U).2.1
  have k:A.K=K:=extreme_ef_k F s ψ ψd v vd
  have k':(A.b u).K=K:=k
  have fs:efFrequency (A.b u) F.k=s:=extreme_ef_s F s ψ ψd v vd
  change _=efGaugeV (A.b u) F.k (A.j u)
  unfold efGaugeV
  rw [fd,fs]
  change _=(f 3 u:ℂ)/(F.q:ℂ)^2*((u:ℂ)*((invariantDenD 3 u:ℂ)/(invariantDen 3 F.K u:ℂ)*(ψ u/K)+ψd u/K)+
    4*(u:ℂ)*(v u/K)/(invariantDen 3 F.K u:ℂ)-vd u/K/3)-
    s/(F.q:ℂ)^2*((u:ℂ)*(ψ u/K)-v u/K/3)-3*(u:ℂ)^2/2*(ψ u/K)
  simp only [Pi.div_apply]
  ring

theorem actual_scaled_longitudinal_UV (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    {h z:ℂ} {M:MetricSources} {N:NormalCoefficients} (B:CoupledUV 3 F.K F.μ s h z M N ψ ψd v vd):
    Tendsto (actualScaledLongElectric F s ψ ψd v vd) (𝓝[>](0:ℝ)) (𝓝 (F.k*z/(F.K:ℂ)))∧
    Tendsto (actualScaledLongCurrent F s ψ ψd v vd) (𝓝[>](0:ℝ))
      (𝓝 (-F.k*s/(F.K:ℂ)*extremalChargeReadout F.K F.μ M N))∧
    Tendsto (actualScaledLongDensity F s ψ ψd v vd) (𝓝[>](0:ℝ))
      (𝓝 (-extremalChargeReadout F.K F.μ M N)):=by
  have n0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μ0.ne'
  have k0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have v0:v 0= -(F.μ:ℂ)*(F.K:ℂ)*extremalChargeReadout F.K F.μ M N:=by
    rw [B.densityReadout]
    unfold extremalChargeReadout
    field_simp [n0] <;>norm_num <;>ring
  refine ⟨?_,?_,?_⟩
  · have C:=((ext_actual_long_gaugeV_limit_of_cont F (L.psiC.mono Ico_subset_Icc_self)
      (L.psiSlopeC.mono Ico_subset_Icc_self) (L.vC.mono Ico_subset_Icc_self) (L.vSlopeC.mono Ico_subset_Icc_self) B).const_mul F.k).div_const (F.μ:ℂ)
    have E:F.k*((F.μ:ℂ)*z/(F.K:ℂ))/(F.μ:ℂ)=F.k*z/(F.K:ℂ):=by field_simp [n0,k0]
    rw [E] at C
    exact C
  · have C:=((axial_static_uv_cont (L.vC.mono Ico_subset_Icc_self)).const_mul (F.k*s/(F.K:ℂ)^2)).div_const (F.μ:ℂ)
    rw [v0] at C
    have E:F.k*s/(F.K:ℂ)^2*(-(F.μ:ℂ)*(F.K:ℂ)*extremalChargeReadout F.K F.μ M N)/(F.μ:ℂ)=
      -F.k*s/(F.K:ℂ)*extremalChargeReadout F.K F.μ M N:=by field_simp [n0,k0] <;>ring
    rw [E] at C
    apply C.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    unfold actualScaledLongCurrent
    rw [extremeEFDensity_eq F S s0 L U]
    simp [efDensityMatrix]
  · have C:=((axial_static_uv_cont (L.vC.mono Ico_subset_Icc_self)).div_const (F.K:ℂ)).div_const (F.μ:ℂ)
    rw [v0] at C
    have E: (-(F.μ:ℂ)*(F.K:ℂ)*extremalChargeReadout F.K F.μ M N)/(F.K:ℂ)/(F.μ:ℂ)=
      -extremalChargeReadout F.K F.μ M N:=by field_simp [n0,k0] <;>ring
    rw [E] at C
    apply C.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    unfold actualScaledLongDensity
    rw [extremeEFDensity_eq F S s0 L U]
    simp [efDensityMatrix]
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
