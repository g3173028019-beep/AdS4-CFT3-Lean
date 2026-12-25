import AdS4CFT3.DiskQESAngularLeadingSourceLipschitz
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pointwise physical leading-state height stability
Upgrade the actual measured response difference to the
pointwise original physical graph height on the physical
chart. Real Lebesgue open sets have positive measure; a.e.
inequality between continuous one-dimensional sections
therefore holds on the actual open interval. Fubini and
physical separate differentiability give every interior
radial depth and every angular position of the full
physical circle, without assuming joint smoothness.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem continuous_interval_le_of_ae {f g : ℝ→ℝ} {a b : ℝ}
    (F : ContinuousOn f (Ioo a b)) (G : ContinuousOn g (Ioo a b))
    (E : ∀ᵐ x ∂volume.restrict (Ioo a b),f x≤g x):
    ∀x∈Ioo a b,f x≤g x := by
  have A:(fun x=>max (f x) (g x))=ᵐ[volume.restrict (Ioo a b)] g:=by
    filter_upwards [E] with x X
    exact max_eq_right X
  have C:ContinuousOn (fun x=>max (f x) (g x)) (Ioo a b):=F.sup' G
  have Q:=Measure.eqOn_open_of_ae_eq A isOpen_Ioo C G
  intro x X
  exact (le_max_left (f x) (g x)).trans_eq (Q X)

theorem actual_separately_continuous_chart_le {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) (C : ℝ)
    (E : ∀ᵐx ∂diskMeasure,|h x.1 x.2-g x.1 x.2|≤C*x.1*sqrt x.1):
    ∀t∈Ioo (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|h t φ-g t φ|≤C*t*sqrt t := by
  have A:∀ᵐt ∂volume.restrict (Ioo (0:ℝ) 1),∀ᵐφ ∂fullCircleVolume,|h t φ-g t φ|≤C*t*sqrt t:=
    Measure.ae_ae_of_ae_prod E
  have B:∀ᵐt ∂volume.restrict (Ioo (0:ℝ) 1),∀φ∈Icc (0:ℝ) (2*π),|h t φ-g t φ|≤C*t*sqrt t:=by
    filter_upwards [A,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t At T
    have FC:Continuous (fun φ=>|h t φ-g t φ|):=continuous_iff_continuousAt.mpr fun φ=>
      (((H.jets.q0 t T φ).continuousAt).sub ((G.jets.q0 t T φ).continuousAt)).abs
    have E0:∀ᵐφ ∂volume.restrict (Ioo (0:ℝ) (2*π)),|h t φ-g t φ|≤C*t*sqrt t:=by
      unfold fullCircleVolume at At
      exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self At
    have F0:=continuous_interval_le_of_ae FC.continuousOn continuous_const.continuousOn E0
    have S0:IsClosed {φ:ℝ | |h t φ-g t φ|≤C*t*sqrt t}:=isClosed_le FC continuous_const
    have F1:Ioo (0:ℝ) (2*π)⊆{φ:ℝ | |h t φ-g t φ|≤C*t*sqrt t}:=F0
    have L:=closure_minimal F1 S0
    rw [closure_Ioo two_pi_pos.ne] at L
    exact L
  intro t T φ P
  have E0:∀ᵐs ∂volume.restrict (Ioo (0:ℝ) 1),|h s φ-g s φ|≤C*s*sqrt s:=by
    filter_upwards [B] with s S
    exact S φ P
  have FC:ContinuousOn (fun s=>|h s φ-g s φ|) (Ioo (0:ℝ) 1):=fun s S=>
    (((H.jets.p0 s S φ).continuousAt.sub ((G.jets.p0 s S φ).continuousAt)).abs).continuousWithinAt
  have GC:Continuous (fun s:ℝ=>C*s*sqrt s):=(continuous_const.mul continuous_id).mul continuous_sqrt
  exact continuous_interval_le_of_ae FC GC.continuousOn E0 t T

theorem actual_physical_leading_pointwise_lipschitz {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (F J : DiskGradientL2)
    (A : periodicLeadingVector H P= -periodicHeightForce H P F)
    (B : periodicLeadingVector G Q= -periodicHeightForce G Q J):
    ∀t∈Ioo (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),
      |h t φ-g t φ|≤stateResponseTraceConstant*‖F-J‖*t*sqrt t := by
  obtain ⟨E,L,w,M,W,R⟩:=actual_leading_physical_source_lipschitz H P G Q F J A B
  have X:∀ᵐx ∂diskMeasure,|h x.1 x.2-g x.1 x.2|≤stateResponseTraceConstant*‖F-J‖*x.1*sqrt x.1:=by
    have Y:∀ᵐx ∂diskMeasure,x.1∈Ioo (0:ℝ) 1:=by
      change ∀ᵐx ∂(volume.restrict (Ioo (0:ℝ) 1)).prod fullCircleVolume,x.1∈Ioo (0:ℝ) 1
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).mpr
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
      exact ae_of_all _ fun _=>T
    filter_upwards [W,Lp.coeFn_sub (diskPhysicalHeightL2 H) (diskPhysicalHeightL2 G),
      (physical_graph_height_memLp H).coeFn_toLp,(physical_graph_height_memLp G).coeFn_toLp,Y] with x W0 Z HH GG T
    change (diskPhysicalHeightL2 H:ℝ×ℝ→ℝ) x=measuredGraphHeight h x at HH
    change (diskPhysicalHeightL2 G:ℝ×ℝ→ℝ) x=measuredGraphHeight g x at GG
    have V:w x=h x.1 x.2-g x.1 x.2:=by
      rw [W0,Z,Pi.sub_apply,HH,GG]
      rfl
    rw [←V]
    exact R x.1 (Ioo_subset_Icc_self T) x.2
  exact actual_separately_continuous_chart_le H G _ X

#print axioms actual_physical_leading_pointwise_lipschitz
end AdS4CFT3.DiskQES.Angular
