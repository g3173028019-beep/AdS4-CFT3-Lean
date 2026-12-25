import AdS4CFT3.ThermalHairHomogeneousLegacyBFEnergyDecomposition
import AdS4CFT3.ThermalHairHomogeneousMovingUVInverseLogProfile
import AdS4CFT3.ThermalHairHomogeneousMovingUVProfile
import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingProfileMul

/-! # Construct the genuine moving UV physical energy profile from the original mass remainder

The finite compact mass-subtracted profile and actual BF
value remainder determine the finite original cutoff by
the exact nonlinear counterterm identity. The reciprocal
logarithm path is constructed from the actual moving radius,
with zero UV terminal and genuine Banach first derivative.
Consequently the physical energy profile and its ordinary
first jet are constructed by bounded profile products,
with the genuine nearby-parameter physical terminal value
    E_ren=M_sub,UV−α β.
No independent energy cutoff parameter profile is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux.DynamicChart
open scoped Topology

theorem actual_moving_UV_energy_profile
    {t μ γ:ℝ} {rH:ℝ→ℝ} {m φ:QBFArealChart→ℝ} {α:ℝ→ℝ}
    {δR δα:ℝ} (DR:HasDerivAt rH δR t) (Rp:0<rH t) (mp:0<μ)
    (Dα:HasDerivAt α δα t)
    (B:MovingUVProfile t rH (fun s r=>legacyOriginalBFValue φ s r-(α s:ℂ)*dynBFLog μ r))
    (M:MovingUVProfile t rH (legacyBFMassLogSubtracted μ γ m φ α)):
    ∃E:MovingUVProfile t rH (legacyOriginalComplexEnergyCutoff μ γ m φ),
      (∀ᶠ s in 𝓝 t,E.data.terminal s=M.data.terminal s-(α s:ℂ)*B.data.terminal s):=by
  let ε:=min B.threshold (min M.threshold (min 1 (Real.exp (2*Real.log (rH t/μ)-1))))
  have ep:0<ε:=lt_min B.positive (lt_min M.positive (lt_min zero_lt_one (Real.exp_pos _)))
  have eB:ε≤B.threshold:=min_le_left _ _
  have eM:ε≤M.threshold:=(min_le_right _ _).trans (min_le_left _ _)
  have e1:ε≤1:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have eS:ε≤Real.exp (2*Real.log (rH t/μ)-1):=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have A:Real.log ε<2*Real.log (rH t/μ):=by
    have T:=Real.log_le_log ep eS
    rw [Real.log_exp] at T
    linarith
  obtain ⟨L,Lrep,Lzero⟩:=actual_moving_inverseLog_profile DR Rp mp ep A
  let P:= (M.data.sub (B.data.scalar α Dα)).sub (L.mul (B.data.mul B.data))
  have DL:HasDerivAt (Real.log ∘ (fun s=>rH s/μ)) ((rH t/μ)⁻¹*(δR/μ)) t:=
    (Real.hasDerivAt_log (div_pos Rp mp).ne').comp t (DR.div_const μ)
  have LC:ContinuousAt (fun s=>2*Real.log (rH s/μ)) t:=(DL.const_mul 2).continuousAt
  have H:∀ᶠ s in 𝓝 t,∀r>rH s,physicalArealCompactCoordinate (rH s) r∈Ioo (0:ℝ) ε→
      legacyOriginalComplexEnergyCutoff μ γ m φ s r=P.path s (movingPhysicalCompactCoordinate rH s r):=by
    filter_upwards [DR.continuousAt.eventually (Ioi_mem_nhds Rp),LC.eventually (Ioi_mem_nhds A),
      B.represents,M.represents,Lrep] with s rs ls BS MS LS
    intro r hr U
    let u:=physicalArealCompactCoordinate (rH s) r
    let x:=movingPhysicalCompactCoordinate rH s r
    have UB:u∈Ioo (0:ℝ) B.threshold:=⟨U.1,U.2.trans_le eB⟩
    have UM:u∈Ioo (0:ℝ) M.threshold:=⟨U.1,U.2.trans_le eM⟩
    have U1:u≤1:=U.2.le.trans e1
    have E0:legacyOriginalBFValue φ s r=(α s:ℂ)*dynBFLog μ r+B.data.path s x:=by
      have e:=BS r hr UB
      linear_combination e
    have logLT:Real.log u<Real.log ε:=Real.log_lt_log U.1 U.2
    have rpos:=rs.trans hr
    have logEq:=physical_compact_BF_log_split rs mp rpos
    have logpos:0<Real.log (r/μ):=by
      rw [logEq]
      change Real.log ε<2*Real.log (rH s/μ) at ls
      linarith only [ls,logLT]
    have ln:dynBFLog μ r≠0:=Complex.ofReal_ne_zero.mpr logpos.ne'
    have inv: L.path s x=(2*dynBFLog μ r)⁻¹:=by
      change L.path s (clampedPhysicalCompactCoordinate u)=_
      rw [LS u U U1]
      unfold dynBFLog
      rw [logEq]
      push_cast
      congr 1
      ring
    rw [legacy_original_energy_cutoff_BF_exact rpos ln E0,MS r hr UM,←inv]
    change M.data.path s x-(α s:ℂ)*B.data.path s x-L.path s x*(B.data.path s x)^2=
      M.data.path s x-α s • B.data.path s x-L.path s x*(B.data.path s x*B.data.path s x)
    simp only [Complex.real_smul,pow_two]
  refine ⟨⟨ε,ep,e1,P,H⟩,?_⟩
  filter_upwards [Lzero] with s L0
  change M.data.terminal s-α s • B.data.terminal s-L.terminal s*(B.data.terminal s*B.data.terminal s)=_
  rw [L0,zero_mul,sub_zero,Complex.real_smul]

#print axioms actual_moving_UV_energy_profile
end AdS4CFT3.Scalar.Thermal.Homogeneous
