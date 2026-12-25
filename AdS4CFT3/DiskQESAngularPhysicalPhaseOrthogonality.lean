import AdS4CFT3.DiskQESAngularPhysicalSinglePhaseGraph

/-!
# Orthogonality of actual classical graph vectors, including a radial mean
This is orthogonality in the genuine weighted physical
Hilbert space, with graph vectors constructed from the
literal derivatives, not from a formal independent modal
Hilbert space. The mean need not obey a modal ODE.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_single_phase_graph_orthogonal {q k : ℕ} (Q : 0<q) (β γ : ℝ)
    {F J v w : ℝ→ℝ} (V : MixedPhysicalModeResponse q F v) (W : MixedPhysicalModeResponse k J w)
    (O : q≠k ∨ cos (β-γ)=0):
    inner ℝ (diskEnergyVector (single_phase_graph_physical V β))
      (diskEnergyVector (single_phase_graph_physical W γ))=0 := by
  rw [disk_energy_inner_exact]
  have E:(∫x,fullCross (measuredGraphR (singlePhaseModeGraph q β v))
      (measuredGraphA (singlePhaseModeGraph q β v)) (measuredGraphR (singlePhaseModeGraph k γ w))
      (measuredGraphA (singlePhaseModeGraph k γ w)) x ∂diskMeasure)=
      ∫x,phaseMeasuredCross q k β γ v w x ∂diskMeasure:=by
    apply integral_congr_ae
    filter_upwards [ae_actual_depth] with x T
    unfold phaseMeasuredCross phaseModeR phaseModeA measuredGraphR measuredGraphA fullCross crossDensity
    dsimp only
    rw [single_phase_graph_actual_radial V β T x.2,
      single_phase_graph_actual_radial W γ T x.2,
      single_phase_graph_actual_angle,single_phase_graph_actual_angle]
  exact E.trans (phase_cross_orthogonal Q β γ V W O)

theorem actual_single_phase_radial_graph_orthogonal {q : ℕ} (Q : 0<q) (β : ℝ)
    {F v f : ℝ→ℝ} (V : MixedPhysicalModeResponse q F v)
    (G : PhysicalFiniteGraph (fun t _φ=>f t)):
    inner ℝ (diskEnergyVector (single_phase_graph_physical V β)) (diskEnergyVector G)=0 := by
  rw [disk_energy_inner_exact]
  let h:=singlePhaseModeGraph q β v
  let g:=fun t (_φ:ℝ)=>f t
  have H:=single_phase_graph_physical V β
  have I:=full_cross_integrable H.measuredR H.measuredA G.measuredR G.measuredA H.finiteQuad G.finiteQuad
  unfold graphCrossValue diskMeasure at *
  rw [integral_prod _ I]
  have E:∀t∈Ioo (0:ℝ) 1,(∫φ in Ioc (0:ℝ) (2*π),
      fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR g) (measuredGraphA g) (t,φ))=0:=by
    intro t T
    have J:(fun φ=>fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR g) (measuredGraphA g) (t,φ))=
        fun φ=>(radialWeight t*deriv v t*deriv f t)*cos ((q:ℝ)*φ+β):=by
      funext φ
      unfold fullCross crossDensity measuredGraphR measuredGraphA g h
      rw [single_phase_graph_actual_radial V β T φ]
      have D:graphAngular (fun t (_φ:ℝ)=>f t) t φ=0:=deriv_const _ _
      change radialWeight t*(deriv v t*cos ((q:ℝ)*φ+β))*deriv f t+
        angularWeight t*graphAngular (singlePhaseModeGraph q β v) t φ*graphAngular (fun t (_φ:ℝ)=>f t) t φ=_
      rw [D]
      ring
    rw [J,integral_const_mul,←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π)]
    have Z:=phased_integer_cosine_mean (q:ℤ) β
    rw [if_neg (by exact_mod_cast Q.ne' : (q:ℤ)≠0)] at Z
    push_cast at Z
    rw [Z,mul_zero]
  have A:(∫t in Ioo (0:ℝ) 1,∫φ in Ioc (0:ℝ) (2*π),fullCross (measuredGraphR h)
      (measuredGraphA h) (measuredGraphR g) (measuredGraphA g) (t,φ))=
      ∫t in Ioo (0:ℝ) 1,(0:ℝ):=setIntegral_congr_fun measurableSet_Ioo E
  simpa using A

#print axioms actual_single_phase_graph_orthogonal
#print axioms actual_single_phase_radial_graph_orthogonal
end AdS4CFT3.DiskQES.Angular
