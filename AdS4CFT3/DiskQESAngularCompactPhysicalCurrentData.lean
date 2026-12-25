import AdS4CFT3.DiskQESAngularCompatibleCompactPhysicalGraph
import AdS4CFT3.DiskQESAngularPeriodicCubicDistributionEquation

/-!
# Actual compact periodic radial/angular current data and physical weak work
For supplied compact-interior currents J_r,J_φ with
genuine classical indicated derivatives, the correct
weak area work is J_r g_t + J_φ g_φ on the true disk
measure. Its integrability follows from actual weighted
current L² representatives and actual physical trial
gradient L², and the divergence source work follows
from the actual state-force and measured height L².
No chart cutoff or formal mode sum replaces the genuine
physical gradient pair.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def compactCurrentRadialDiv (J : ℝ→ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  deriv (fun t=>J t x.2) x.1

def compactCurrentAngularDiv (J : ℝ→ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  deriv (J x.1) x.2

def compactCurrentRadialWeakWork (J g : ℝ→ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  J x.1 x.2*measuredGraphR g x

def compactCurrentAngularWeakWork (J g : ℝ→ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  J x.1 x.2*measuredGraphA g x

structure CompactPhysicalCurrentData (a b : ℝ) (J K : ℝ→ℝ→ℝ):Prop where
  rimPos : 0<a
  order : a<b
  axisLt : b<1
  radialDifferentiable : ∀t φ,DifferentiableAt ℝ (fun s=>J s φ) t
  angularDifferentiable : ∀t φ,DifferentiableAt ℝ (K t) φ
  radialDivContinuous : Continuous (compactCurrentRadialDiv J)
  angularDivContinuous : Continuous (compactCurrentAngularDiv K)
  angularPeriodic : ∀t φ,K t (φ+2*π)=K t φ
  radialSupport : ∀t∉Ioo a b,∀φ,J t φ=0
  angularSupport : ∀t∉Ioo a b,∀φ,K t φ=0
  radialDivSupport : ∀x:ℝ×ℝ,x.1∉Ioo a b→compactCurrentRadialDiv J x=0
  angularDivSupport : ∀x:ℝ×ℝ,x.1∉Ioo a b→compactCurrentAngularDiv K x=0
  weightedRadialL2 : MemLp (fun x:ℝ×ℝ=>J x.1 x.2/sqrt (radialWeight x.1)) 2 diskMeasure
  weightedAngularL2 : MemLp (fun x:ℝ×ℝ=>K x.1 x.2/sqrt (angularWeight x.1)) 2 diskMeasure
  radialDivL2 : MemLp (compactCurrentRadialDiv J) 2 diskMeasure
  angularDivL2 : MemLp (compactCurrentAngularDiv K) 2 diskMeasure

theorem compact_current_radial_work_integrable {a b : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (G : PhysicalFiniteGraph g):
    Integrable (compactCurrentRadialWeakWork J g) diskMeasure := by
  have I:Integrable (fun x:ℝ×ℝ=>(J x.1 x.2/sqrt (radialWeight x.1))*physicalWeightedR g x) diskMeasure:=
    S.weightedRadialL2.integrable_mul (physical_weighted_R_memLp G)
  apply I.congr
  filter_upwards [ae_actual_depth] with x X
  have P:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  unfold compactCurrentRadialWeakWork physicalWeightedR
  field_simp [(sqrt_pos.mpr P).ne']

theorem compact_current_angular_work_integrable {a b : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (G : PhysicalFiniteGraph g):
    Integrable (compactCurrentAngularWeakWork K g) diskMeasure := by
  have I:Integrable (fun x:ℝ×ℝ=>(K x.1 x.2/sqrt (angularWeight x.1))*physicalWeightedA g x) diskMeasure:=
    S.weightedAngularL2.integrable_mul (physical_weighted_A_memLp G)
  apply I.congr
  filter_upwards [ae_actual_depth] with x X
  have P:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  unfold compactCurrentAngularWeakWork physicalWeightedA
  field_simp [(sqrt_pos.mpr P).ne']

theorem compact_current_radial_source_work_integrable {a b : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (G : PhysicalFiniteGraph g):
    Integrable (fun x=>compactCurrentRadialDiv J x*measuredGraphHeight g x) diskMeasure :=
  S.radialDivL2.integrable_mul (physical_graph_height_memLp G)

theorem compact_current_angular_source_work_integrable {a b : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (G : PhysicalFiniteGraph g):
    Integrable (fun x=>compactCurrentAngularDiv K x*measuredGraphHeight g x) diskMeasure :=
  S.angularDivL2.integrable_mul (physical_graph_height_memLp G)

def compactCurrentRadialProductWork (J g : ℝ→ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  compactCurrentRadialDiv J x*measuredGraphHeight g x+compactCurrentRadialWeakWork J g x

def compactCurrentAngularProductWork (J g : ℝ→ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  compactCurrentAngularDiv J x*measuredGraphHeight g x+compactCurrentAngularWeakWork J g x

theorem compact_current_radial_product_work_integrable {a b : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (G : PhysicalFiniteGraph g):
    Integrable (compactCurrentRadialProductWork J g) diskMeasure :=
  (compact_current_radial_source_work_integrable S G).add (compact_current_radial_work_integrable S G)

theorem compact_current_angular_product_work_integrable {a b : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (G : PhysicalFiniteGraph g):
    Integrable (compactCurrentAngularProductWork K g) diskMeasure :=
  (compact_current_angular_source_work_integrable S G).add (compact_current_angular_work_integrable S G)

#print axioms compact_current_radial_product_work_integrable
#print axioms compact_current_angular_product_work_integrable
end AdS4CFT3.DiskQES.Angular
