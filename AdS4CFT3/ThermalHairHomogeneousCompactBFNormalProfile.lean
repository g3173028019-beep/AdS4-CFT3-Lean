import AdS4CFT3.ThermalHairHomogeneousMovingUVProfile
import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingProfileLinear
import AdS4CFT3.ThermalHairHomogeneousCompactBFNormalFromValue

/-! # Construct the true strong BF normal profile from the compact value remainder

For the actual nonlinear BF value X=αL+B(s,u), the ordinary
physical normal is N=α−2u B_u. Consequently L(N−α) is
the exact compact expression
     (u log u) B_u − 2 log(R/μ) (u B_u).
First-order Banach profiles of the two weighted radial
derivatives construct the true physical strong normal
profile. Their zero UV terminals give its genuine zero
terminal. No independent nonlinear BF normal profile is
assumed, and the representation is on each actual nearby
moving exterior UV tail.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux.DynamicChart
open scoped Topology

structure CompactBFValueWeightedNormalData
    {t:ℝ} {rH:ℝ→ℝ} {φ:QBFArealChart→ℝ} {μ:ℝ} {α:ℝ→ℝ}
    (B:MovingUVProfile t rH (fun s r=>legacyOriginalBFValue φ s r-(α s:ℂ)*dynBFLog μ r)) where
  normal : PhysicalMovingProfilePath t
  logNormal : PhysicalMovingProfilePath t
  zeroNormal : ∀ᶠ s in 𝓝 t,normal.terminal s=0
  zeroLogNormal : ∀ᶠ s in 𝓝 t,logNormal.terminal s=0
  represents : ∀ᶠ s in 𝓝 t,∀u∈Ioo (0:ℝ) B.threshold,∃b:ℂ,
    HasDerivAt (frozenPhysicalCompactProfile (B.data.path s)) b u∧
      normal.path s (clampedPhysicalCompactCoordinate u)=u • b∧
      logNormal.path s (clampedPhysicalCompactCoordinate u)=(u*Real.log u) • b

theorem CompactBFValueWeightedNormalData.actual_strong_normal_profile
    {t μ:ℝ} {rH:ℝ→ℝ} {φ:QBFArealChart→ℝ} {α:ℝ→ℝ}
    (B:MovingUVProfile t rH (fun s r=>legacyOriginalBFValue φ s r-(α s:ℂ)*dynBFLog μ r))
    (N:CompactBFValueWeightedNormalData B)
    {δR:ℝ} (DR:HasDerivAt rH δR t) (Rp:0<rH t) (mp:0<μ)
    (scalarRadial:∀ᶠ s in 𝓝 t,∀r>rH s,DifferentiableAt ℝ (qBFFamilySlice φ s) r):
    ∃Q:MovingUVProfile t rH
      (fun s r=>dynBFLog μ r*(legacyWeakBFNormal φ s r-(α s:ℂ))),
      (∀ᶠ s in 𝓝 t,Q.data.terminal s=0):=by
  let c:=fun s:ℝ=>2*Real.log (rH s/μ)
  have DL:HasDerivAt (fun s=>Real.log (rH s/μ)) ((rH t/μ)⁻¹*(δR/μ)) t:=by
    change HasDerivAt (Real.log ∘ (fun s=>rH s/μ)) ((rH t/μ)⁻¹*(δR/μ)) t
    exact (Real.hasDerivAt_log (div_pos Rp mp).ne').comp t (DR.div_const μ)
  have DC:DifferentiableAt ℝ c t:=(DL.const_mul 2).differentiableAt
  let P:=N.logNormal.sub (N.normal.scalar c DC.hasDerivAt)
  have H:∀ᶠ s in 𝓝 t,∀r>rH s,physicalArealCompactCoordinate (rH s) r∈Ioo (0:ℝ) B.threshold→
      dynBFLog μ r*(legacyWeakBFNormal φ s r-(α s:ℂ))=
        P.path s (movingPhysicalCompactCoordinate rH s r):=by
    filter_upwards [DR.continuousAt.eventually (Ioi_mem_nhds Rp),B.represents,N.represents,scalarRadial] with s rs X E D
    intro r hr U
    let u:=physicalArealCompactCoordinate (rH s) r
    obtain ⟨b,bD,b0,b1⟩:=E u U
    have X0:∀x>rH s,physicalArealCompactCoordinate (rH s) x∈Ioo (0:ℝ) B.threshold→
        legacyOriginalBFValue φ s x=(α s:ℂ)*dynBFLog μ x+
          frozenPhysicalCompactProfile (B.data.path s) (physicalArealCompactCoordinate (rH s) x):=by
      intro x hx ux
      have e:=X x hx ux
      change _-_=frozenPhysicalCompactProfile (B.data.path s) (physicalArealCompactCoordinate (rH s) x) at e
      linear_combination e
    have n0:=actual_weak_compact_BF_normal_from_value rs mp hr U bD (D r hr) X0
    have J:=actual_compact_BF_weighted_normal_identity rs mp (rs.trans hr) n0
    change _=N.logNormal.path s (clampedPhysicalCompactCoordinate u)-
      c s • N.normal.path s (clampedPhysicalCompactCoordinate u)
    rw [b0,b1,J]
    unfold c
    simp only [Complex.real_smul,Complex.ofReal_mul]
    ring
  refine ⟨⟨B.threshold,B.positive,B.below_one,P,H⟩,?_⟩
  filter_upwards [N.zeroNormal,N.zeroLogNormal] with s n0 n1
  change N.logNormal.terminal s-c s • N.normal.terminal s=0
  rw [n0,n1,smul_zero,sub_zero]

theorem MovingUVProfile.actual_BF_value_fixed_radius
    {t μ:ℝ} {rH:ℝ→ℝ} {φ:QBFArealChart→ℝ} {α:ℝ→ℝ}
    (B:MovingUVProfile t rH (fun s r=>legacyOriginalBFValue φ s r-(α s:ℂ)*dynBFLog μ r))
    (D:ContinuousAt rH t) (Rp:0<rH t):
    ∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,legacyOriginalBFValue φ s r=(α s:ℂ)*dynBFLog μ r+
      B.data.path s (movingPhysicalCompactCoordinate rH s r):=by
  filter_upwards [B.fixed_radius_representation D Rp] with r H
  filter_upwards [H] with s E
  linear_combination E

#print axioms CompactBFValueWeightedNormalData.actual_strong_normal_profile
end AdS4CFT3.Scalar.Thermal.Homogeneous
