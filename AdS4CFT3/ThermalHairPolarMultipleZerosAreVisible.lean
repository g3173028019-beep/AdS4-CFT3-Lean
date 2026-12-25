import AdS4CFT3.ThermalHairPolarGlobalCharacteristicIff
import AdS4CFT3.ThermalHairPolarSpectralVisiblePole

/-!
# Boundary observability prevents complete cancellation even at a multiple zero

At a regular frequency the two driven Green columns reconstruct both
independently normalized incident waves. If both columns had finite
limits at an isolated source zero, the same identities would survive
taking the limit. The nonzero source-null horizon direction would
then be invisible in all outputs, contrary to observability. No
nonzero derivative or simple-zero assumption enters the argument.
Individual components can still have removable singularities.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

theorem SpectralMatrix.recover_incident (M : SpectralMatrix) (U V : ℂ→Cell) {z : ℂ} (n : M.det z≠0) :
    M.m₀ z • M.tensor U V 1 0 z+M.j₀ z • M.tensor U V 0 1 z=U z ∧
    M.m₁ z • M.tensor U V 1 0 z+M.j₁ z • M.tensor U V 0 1 z=V z :=by
  dsimp [SpectralMatrix.det] at n
  have unit:=mul_inv_cancel₀ n
  constructor <;> funext i <;>
    simp only [SpectralMatrix.tensor,SpectralMatrix.size,SpectralMatrix.matter,SpectralMatrix.det,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,one_mul,mul_one,zero_mul,mul_zero,sub_zero,zero_sub,div_eq_mul_inv]
  · linear_combination (norm:=ring) U z i*unit
  · linear_combination (norm:=ring) V z i*unit

theorem SpectralMatrix.visible_at_any_order {M : SpectralMatrix} {U V : ℂ→Cell} {z : ℂ}
    (J : M.IsAnalyticAt z) (u : ContinuousAt U z) (v : ContinuousAt V z) (zero : M.det z=0)
    (isolated : ∀ᶠ q in 𝓝[≠]z,M.det q≠0) (obs : M.observable U V z) :
    (¬∃L : Cell,Tendsto (M.tensor U V 1 0) (𝓝[≠]z) (𝓝 L)) ∨
    (¬∃L : Cell,Tendsto (M.tensor U V 0 1) (𝓝[≠]z) (𝓝 L)) :=by
  by_contra! both
  obtain ⟨⟨X,x⟩,⟨Y,y⟩⟩:=both
  have a:=((J.metric₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul x).add
    ((J.drive₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul y)
  have b:=((J.metric₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul x).add
    ((J.drive₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul y)
  have e:M.m₀ z • X+M.j₀ z • Y=U z:=tendsto_nhds_unique
    (a.congr' (isolated.mono fun q h=>(M.recover_incident U V h).1)) (u.tendsto.mono_left nhdsWithin_le_nhds)
  have f:M.m₁ z • X+M.j₁ z • Y=V z:=tendsto_nhds_unique
    (b.congr' (isolated.mono fun q h=>(M.recover_incident U V h).2)) (v.tendsto.mono_left nhdsWithin_le_nhds)
  obtain ⟨c,t,n,p,q⟩:=homogeneous_horizon (M:=M.m₀ z) (N:=M.m₁ z) (A:=M.j₀ z) (B:=M.j₁ z) zero
  dsimp [drive] at p q
  have pm:c*M.m₀ z+t*M.m₁ z=0:=by linear_combination p
  have pj:c*M.j₀ z+t*M.j₁ z=0:=by linear_combination q
  have dead:c • U z+t • V z=0:=by
    rw [←e,←f,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,add_add_add_comm,←add_smul,←add_smul,pm,pj,zero_smul,zero_smul,add_zero]
  have pair:=obs c t pm pj dead
  exact n.elim (fun h=>h pair.1) (fun h=>h pair.2)

#print axioms SpectralMatrix.visible_at_any_order
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
