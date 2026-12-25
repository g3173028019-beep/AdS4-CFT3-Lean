import AdS4CFT3.DiskQESAngularActualPhasePairMeasuredEnergy
import AdS4CFT3.DiskQESAngularCubicSourceModeWeightedWork

/-!
# Actual cubic output modal energy bounded by the dual source modal energy
The actual on-shell modal energy equals the measured work
of its radial cosine and angular sine source moments.
Weighted Young's inequality gives E_q ≤ ∫[(A_q/√p)²+
(B_q/√w)²]. This holds for the actual closed representatives
as their height and slope agree a.e. with the physical
on-shell representatives, so their full true energies and
all source work integrals agree. This is the physical
resolvent contraction needed for q-weighted regularity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def physicalCubicDualModeDensity (h : ℝ→ℝ→ℝ) (q : ℕ) (β t : ℝ) :=
  (cubicSourceRadialCosMoment h q β t/sqrt (radialWeight t))^2+
    (cubicSourceAngularSinMoment h q β t/sqrt (angularWeight t))^2

theorem actual_cubic_source_dual_density_integrable {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ}
    (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (q : ℕ) (β : ℝ):
    IntegrableOn (physicalCubicDualModeDensity h q β) (Ioo (0:ℝ) 1) volume := by
  obtain ⟨R,A⟩:=actual_cubic_source_mode_normalized_memLp H B0 D q β
  exact R.integrable_sq.add A.integrable_sq

theorem actual_cubic_positive_mode_dual_energy_bound {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (H : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (q : ℕ) (Q : 0<q) (β : ℝ) {v : ℝ→ℝ}
    (G : let H0:=infinite_closed_graph_physical H.smooth α O
      let P:=infinite_closed_graph_circle_periodic n α j
      let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
        (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
      let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
      let U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
      let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
      PhysicalMeasuredClosedMode q (infiniteCubicModeSource n α j q β) z u β v):
    actualModeEnergy q v≤∫t in Ioo (0:ℝ) 1,physicalCubicDualModeDensity (infiniteClosedGraph n α j) q β t := by
  dsimp only at G
  let h:=infiniteClosedGraph n α j
  let A:=cubicSourceRadialCosMoment h q β
  let B:=cubicSourceAngularSinMoment h q β
  let J:=physicalCubicDualModeDensity h q β
  have H0:=infinite_closed_graph_physical H.smooth α O
  have B0:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  have I:=actual_cubic_source_dual_density_integrable H0 B0 (fun x X=>actual_infinite_quad_uniform_bound H α X) q β
  obtain ⟨w,ℓ,WC,W,Wm,Wd,WR,WA,WN,W1,WE⟩:=actual_infinite_cubic_positive_mode_full_energy H α O q Q β
  have M0:w=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] v:=Wm.trans G.measuredHeight.symm
  have D0:deriv w=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] deriv v:=Wd.trans G.measuredSlope.symm
  have E0:(∫t in Ioo (0:ℝ) 1,physicalClassicalModeDensity q w t)=actualModeEnergy q v:=by
    rw [←(physical_classical_mode_density_integral G.physical).2]
    apply integral_congr_ae
    filter_upwards [M0,D0] with t T X
    unfold physicalClassicalModeDensity
    rw [T,X]
  obtain ⟨S,T0⟩:=actual_cubic_source_full_modal_work_integrable H0 B0
    (fun x X=>actual_infinite_quad_uniform_bound H α X) q β W.jets WR WA
  have IR:IntegrableOn (physicalClassicalModeDensity q w) (Ioo (0:ℝ) 1) volume:=WR.add WA
  have IJ:IntegrableOn J (Ioo (0:ℝ) 1) volume:=I
  have L:(∫t in Ioo (0:ℝ) 1,2*(A t*deriv w t-(q:ℝ)*B t*w t))≤
      ∫t in Ioo (0:ℝ) 1,physicalClassicalModeDensity q w t+J t:=by
    apply integral_mono_ae ((S.sub T0).const_mul 2) (IR.add IJ)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    have W0:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
    have R0:2*A t*deriv w t≤radialWeight t*(deriv w t)^2+(A t/sqrt (radialWeight t))^2:=by
      have K:=sq_nonneg (sqrt (radialWeight t)*deriv w t-A t/sqrt (radialWeight t))
      have E:sqrt (radialWeight t)*deriv w t*(A t/sqrt (radialWeight t))=A t*deriv w t:=by
        field_simp [(sqrt_pos.mpr P).ne'] <;> ring
      rw [sub_sq,mul_pow,sq_sqrt P.le] at K
      nlinarith only [K,E]
    have A0:-(2*(q:ℝ)*B t*w t)≤(q:ℝ)^2*angularWeight t*(w t)^2+(B t/sqrt (angularWeight t))^2:=by
      have K:=sq_nonneg ((q:ℝ)*sqrt (angularWeight t)*w t+B t/sqrt (angularWeight t))
      have E:(q:ℝ)*sqrt (angularWeight t)*w t*(B t/sqrt (angularWeight t))=(q:ℝ)*B t*w t:=by
        field_simp [(sqrt_pos.mpr W0).ne'] <;> ring
      rw [add_sq,mul_pow,mul_pow,sq_sqrt W0.le] at K
      nlinarith only [K,E]
    change 2*(A t*deriv w t-(q:ℝ)*B t*w t)≤physicalClassicalModeDensity q w t+J t
    unfold physicalClassicalModeDensity J physicalCubicDualModeDensity
    dsimp only [A,B] at *
    nlinarith only [R0,A0]
  rw [integral_const_mul,integral_add IR IJ] at L
  have EE:(∫t in Ioo (0:ℝ) 1,physicalClassicalModeDensity q w t)=∫t in Ioo (0:ℝ) 1,A t*deriv w t-(q:ℝ)*B t*w t:=WE
  rw [←EE] at L
  change 2*(∫t in Ioo (0:ℝ) 1,physicalClassicalModeDensity q w t)≤
    (∫t in Ioo (0:ℝ) 1,physicalClassicalModeDensity q w t)+∫t in Ioo (0:ℝ) 1,J t at L
  rw [E0] at L
  linarith only [L]

#print axioms actual_cubic_positive_mode_dual_energy_bound
end AdS4CFT3.DiskQES.Angular
