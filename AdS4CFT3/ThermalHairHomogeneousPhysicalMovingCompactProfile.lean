import AdS4CFT3.ThermalHairHomogeneousMovingArealCompactCoordinate

/-! # Finite renormalized profiles in the original moving compact radial chart

The genuine compact variable u=(R/r)² is interior precisely
for r>R>0. For each frozen profile the actual spatial evaluation
jet in this chart is 2δR/R times u Q_u and tends to zero when
u Q_u→0 at the UV end. The same Banach derivative then gives
the correct ordinary finite energy variation at fixed r and
its renormalized UV value, even on a moving horizon family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real Complex
open scoped Topology

theorem physicalArealCompact_mem {R r:ℝ} (Rp:0<R) (hr:R<r):
    physicalArealCompactCoordinate R r∈Ioo (0:ℝ) 1:=by
  have rp:=Rp.trans hr
  have q:0<R/r:=div_pos Rp rp
  have h:R/r<1:=(div_lt_iff₀ rp).mpr (by simpa only [one_mul] using hr)
  refine ⟨sq_pos_of_pos q,?_⟩
  have E:((R/r)*(R/r))<(R/r)*1:=mul_lt_mul_of_pos_left h q
  unfold physicalArealCompactCoordinate
  nlinarith [E]

def frozenPhysicalCompactProfile (Q:C(PhysicalCompactInterval,ℂ)) (u:ℝ):ℂ:=
  Q (clampedPhysicalCompactCoordinate u)

theorem physical_moving_frozen_profile_jets
    {R:ℝ→ℝ} {t δR:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t)
    (Q:C(PhysicalCompactInterval,ℂ))
    (smooth:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (frozenPhysicalCompactProfile Q) u)
    (rate:Tendsto (fun u:ℝ=>u • deriv (frozenPhysicalCompactProfile Q) u)
      (𝓝[>](0:ℝ)) (𝓝 0)):
    ∃move:ℝ→ℂ,
      (∀ᶠ r in atTop,HasDerivAt (fun s=>Q (movingPhysicalCompactCoordinate R s r)) (move r) t)∧
        Tendsto move atTop (𝓝 0):=by
  let F:=frozenPhysicalCompactProfile Q
  let move:=fun r:ℝ=>(2*δR/R t:ℝ) • ((physicalArealCompactCoordinate (R t) r) •
      deriv F (physicalArealCompactCoordinate (R t) r))
  refine ⟨move,?_,physical_frozen_profile_movement_vanish Rp rate⟩
  filter_upwards [eventually_gt_atTop (R t)] with r hr
  exact physical_frozen_profile_movement_jet D Rp (Rp.trans hr) (smooth _ (physicalArealCompact_mem Rp hr))

theorem physical_moving_compact_energy_profile_variation
    {R:ℝ→ℝ} {t δR:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t)
    {Q:ℝ→C(PhysicalCompactInterval,ℂ)} {Q1:C(PhysicalCompactInterval,ℂ)}
    (QD:HasDerivAt Q Q1 t)
    (smooth:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (frozenPhysicalCompactProfile (Q t)) u)
    (rate:Tendsto (fun u:ℝ=>u • deriv (frozenPhysicalCompactProfile (Q t)) u)
      (𝓝[>](0:ℝ)) (𝓝 0))
    {E:ℝ→ℝ→ℂ}
    (H:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,E s r=Q s (movingPhysicalCompactCoordinate R s r)):
    HasDerivAt (fun s=>Q s physicalCompactUV) (Q1 physicalCompactUV) t∧
      Tendsto (E t) atTop (𝓝 (Q t physicalCompactUV))∧
      Tendsto (fun r=>deriv (fun s=>E s r) t) atTop (𝓝 (Q1 physicalCompactUV)):=by
  obtain ⟨move,M,M0⟩:=physical_moving_frozen_profile_jets D Rp (Q t) smooth rate
  exact moving_compact_cutoff_profile_variation QD (movingPhysicalCompactCoordinate_UV Rp) M0
    (Eventually.of_forall fun _=>movingPhysicalCompactCoordinate_parameter_continuous D.continuousAt) M H

#print axioms physical_moving_frozen_profile_jets
#print axioms physical_moving_compact_energy_profile_variation
end AdS4CFT3.Scalar.Thermal.Homogeneous
