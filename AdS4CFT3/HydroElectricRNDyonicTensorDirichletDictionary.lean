import AdS4CFT3.HydroElectricRNDyonicTensorAllSources
import AdS4CFT3.HydroElectricRNDyonicTensorRenormalizedStress
import AdS4CFT3.HydroElectricRNDyonicClosedTensorHalfPlane
/-!
# Dyonic spin-two boundary data: automatic Dirichlet and stress traces

The full asymptotic Dirichlet-to-stress map is defined on every strong
homogeneous exterior wave: existence of strain and cubic stress limits is
proved by the radial equation. In the causal closed half-plane a nonzero
future-horizon-regular field necessarily has nonzero boundary strain, so
it can be normalized to unit source. No all-frequency mode construction
is being assumed here; existence of one nonzero regular field is an
explicit, strictly weaker separate IVP premise.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open UV Polarizations

theorem complete_boundary_data {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H):
    ∃s A:ℂ,Tendsto H atTop (𝓝 s) ∧
      Tendsto (fun r:ℝ=>flux h n b z H r-z^2*s*r) atTop (𝓝 A) ∧
      Tendsto (fun r:ℝ=>(r:ℂ)^3*(H r-s*(1-z*(r⁻¹:ℝ)))) atTop (𝓝 (-A/3)):=by
  obtain ⟨s,L⟩:=source_exists hp S
  obtain ⟨A,J,_,R⟩:=renormalized_stress hp S L
  exact ⟨s,A,L,J,R⟩

theorem nonzero_source {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (causal:z.re≤0) (S:shell h n b z H) (I:ingoing h H) (nz:∃r:ℝ,h<r ∧H r≠0):
    ∃s A:ℂ,s≠0 ∧Tendsto H atTop (𝓝 s) ∧
      Tendsto (fun r:ℝ=>flux h n b z H r-z^2*s*r) atTop (𝓝 A) ∧
      Tendsto (fun r:ℝ=>(r:ℂ)^3*(H r-s*(1-z*(r⁻¹:ℝ)))) atTop (𝓝 (-A/3)):=by
  obtain ⟨s,A,L,J,R⟩:=complete_boundary_data hp S
  refine ⟨s,A,?_,L,J,R⟩
  intro zero;rw [zero] at L
  exact no_closed_mode hp hot causal ⟨H,I,S,L,nz⟩

theorem source_normalized {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (causal:z.re≤0) (S:shell h n b z H) (I:ingoing h H) (nz:∃r:ℝ,h<r ∧H r≠0):
    ∃G:ℂ,trace h n b z 1 (fun r:ℝ=>z^2*r) G ∧
       ∀source stress:ℂ × ℂ,twoTrace h n b z (fun r:ℝ=>z^2*r) source stress ↔
         stress=(source.1*G,source.2*G):=by
  obtain ⟨s,A,e,L,J,_⟩:=nonzero_source hp hot causal S I nz
  have ex:trace h n b z s (fun r:ℝ=>z^2*s*r) A:=⟨H,I,S,L,J⟩
  have row:=scaled s⁻¹ ex
  have ct:(fun r:ℝ=>s⁻¹*(z^2*s*r))=(fun r:ℝ=>z^2*r):=by funext r;field_simp [e]
  rw [inv_mul_cancel₀ e,ct] at row
  exact ⟨s⁻¹*A,row,fun p q=>retarded_graph hp hot causal row p q⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
