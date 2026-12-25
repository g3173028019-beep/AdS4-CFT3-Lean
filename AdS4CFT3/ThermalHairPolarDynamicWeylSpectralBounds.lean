import AdS4CFT3.ThermalHairPolarDynamicPhysicalWeylPackets
import AdS4CFT3.ThermalHairPolarDynamicActualRobinOffaxis

/-!
# Real-axis reduction and bounded growth in the physical packet language

The verified original five-field results apply uniformly
to the true normalized source problem. Dirichlet and
real Robin have no off-axis growth; real growth is bounded
above independently of the individual mode.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex
open scoped Topology

namespace WeylBackground

variable {P:PhysicalWeylProblem} (B:WeylBackground P)
include B

theorem dirichlet_free_offaxis {z:ℂ} (zr:0<z.re) (zi:z.im≠0):
    DirichletFree P z:=by
  intro β w W
  obtain ⟨h,j,MT⟩:=W.metric
  have zn:z≠0:=by intro h;rw [h,Complex.zero_re] at zr;exact lt_irrefl _ zr
  have l2:P.lam+2≠0:=by linarith [B.lampos]
  have Q:=actual_compact_pencil_path B.jets B.geom B.smooth W.onShell B.gpos.ne'
    B.lampos.ne' l2 zn B.lapse B.ell
  obtain ⟨Wp,Kp⟩:=actual_positive_spectral_blocks B.gpos B.lampos B.exterior
  let u:=actualReducedPhase P.d P.s P.Z P.p P.b P.g P.lam z w
  have I:Tendsto (fun r=>imaginaryEnergy (u r)) (𝓝[>]P.R) (𝓝 0):=
    actual_incoming_imaginary_zero (u:=u) (W.incoming 0) (W.incoming 1) (W.incoming 2) (W.incoming 3)
  have UV0:=actual_driven_imaginary_UV B.jets B.gpos B.lampos B.exterior B.metricInfinity
    B.gradientRate B.mupos zn MT W.BF
  have UV:Tendsto (fun r=>imaginaryEnergy (actualReducedPhase P.d P.s P.Z P.p P.b P.g P.lam z w r))
      atTop (𝓝 0):=by simpa only [mul_zero,Complex.zero_im] using UV0
  have off:(z^2).im≠0:=by simpa only [Complex.sub_im,Complex.one_im,sub_zero] using squared_growth_offaxis zr zi
  have Z := pencil_offaxis_exclusion Q off Wp Kp I UV
  exact original_mode_zero_of_canonical_zero B.jets B.gpos B.lampos B.lapse zn W.onShell Z

theorem robin_growth_is_real {κ:ℝ} {z:ℂ} (zr:0<z.re) (W:RealRobinMode P κ z):
    z.im=0:=by
  by_contra zi
  obtain ⟨α,w,W,N⟩:=W
  have V:=actual_robin_offaxis_growth_exclusion B.jets B.geom B.smooth B.gpos B.lampos B.exterior
    B.lapse B.ell B.metricInfinity B.gradientRate B.mupos zr zi W.onShell W.incoming W.metric ⟨α,W.BF⟩
  obtain ⟨r,hr,h⟩:=N
  exact h (V r hr)

theorem physical_force_tail :
    Tendsto (fun r:ℝ=>(r:ℂ)*(P.b r:ℂ)) atTop (𝓝 0):=by
  have h:=real_tendsto_asComplex ((tendsto_pi_nhds.mp B.exterior.uv) 4)
  change Tendsto (fun r:ℝ=>((r*P.b r:ℝ):ℂ)) atTop (𝓝 (0:ℂ)) at h
  simpa only [Complex.ofReal_mul] using h

theorem dirichlet_real_growth_cutoff :
    ∃ C:ℝ,0≤C∧∀z:ℝ,0<z→C<z^2→DirichletFree P (z:ℂ):=by
  obtain ⟨C,C0,H⟩:=actual_real_growth_finite_bound B.jets B.geom B.smooth B.gpos B.lampos
    B.exterior B.lapse B.ell B.metricInfinity B.physical_force_tail B.mupos
  refine ⟨C,C0,?_⟩
  intro z zp hz β w W
  exact H z zp hz w W.onShell W.incoming W.metric ⟨β,W.BF⟩

theorem robin_real_growth_cutoff (κ:ℝ)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0)):
    ∃ C:ℝ,0≤C∧∀z:ℝ,0<z→C<z^2→¬RealRobinMode P κ (z:ℂ):=by
  obtain ⟨C,C0,H⟩:=actual_real_robin_growth_finite_bound B.jets B.geom B.smooth B.gpos B.lampos
    B.exterior B.lapse B.ell B.metricInfinity B.gradientRate bgQ (κ:=κ) B.mupos
  refine ⟨C,C0,?_⟩
  intro z zp hz W
  obtain ⟨α,w,W,N⟩:=W
  have V:=H z zp hz w W.onShell W.incoming W.metric ⟨α,W.BF⟩
  obtain ⟨r,hr,h⟩:=N
  exact h (V r hr)

end WeylBackground

#print axioms WeylBackground.dirichlet_free_offaxis
#print axioms WeylBackground.robin_growth_is_real
#print axioms WeylBackground.dirichlet_real_growth_cutoff
#print axioms WeylBackground.robin_real_growth_cutoff
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
