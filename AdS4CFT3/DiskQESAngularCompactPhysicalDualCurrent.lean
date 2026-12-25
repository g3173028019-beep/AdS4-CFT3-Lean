import AdS4CFT3.DiskQESAngularAffineQESFenchelDualCertificate
import AdS4CFT3.DiskQESAngularActualCompactCurrentQES

/-!
# Actual compact physical current gives a full weak dual certificate without inverse curl
A supplied compact-interior current pair is weighted
into its genuine physical two-component L² current.
Its measured divergence / ε is the supplied affine
state force. The actual all-periodic-test Green identity
extends by genuine density and continuity to the full
periodic weak space. A subcritical (or merely closed
saturation disk) bound alone therefore supplies a
rigorous generalized-entropy lower bound, without
the separate inverse-slope compatibility hypothesis
needed to construct an actual smooth solution graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def compactPhysicalDualCurrent {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K):DiskEnergyHilbert:=
  WithLp.toLp 2 ![S.weightedRadialL2.toLp _,S.weightedAngularL2.toLp _]

theorem actual_compact_physical_dual_current_reps {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K):
    ((compactPhysicalDualCurrent S) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun x=>J x.1 x.2/sqrt (radialWeight x.1)) ∧
    ((compactPhysicalDualCurrent S) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun x=>K x.1 x.2/sqrt (angularWeight x.1)):=
  ⟨S.weightedRadialL2.coeFn_toLp,S.weightedAngularL2.coeFn_toLp⟩

theorem actual_compact_physical_dual_current_admissible {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K)
    (B : ∀t∈Ioo (0:ℝ) 1,∀φ,t^2*((J t φ)^2/radialWeight t+(K t φ)^2/angularWeight t)≤1):
    PhysicalDualCurrentAdmissible (compactPhysicalDualCurrent S) := by
  obtain ⟨R,A⟩:=actual_compact_physical_dual_current_reps S
  filter_upwards [R,A,ae_actual_depth] with x U V X
  rw [U,V,div_pow,div_pow,sq_sqrt (show 0≤radialWeight x.1 from
    (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le),
    sq_sqrt (show 0≤angularWeight x.1 from (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le)]
  exact B x.1 X x.2

theorem actual_compact_current_dual_physical_test_pair {a b : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (G : PhysicalFiniteGraph g):
    inner ℝ (compactPhysicalDualCurrent S) (diskEnergyVector G)=
      ∫x,(compactCurrentRadialWeakWork J g x+compactCurrentAngularWeakWork K g x) ∂diskMeasure := by
  rw [actual_weak_energy_pair_integral]
  apply integral_congr_ae
  obtain ⟨R,T⟩:=actual_compact_physical_dual_current_reps S
  have A:((diskEnergyVector G) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR g:=(physical_weighted_R_memLp G).coeFn_toLp
  have B:((diskEnergyVector G) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA g:=(physical_weighted_A_memLp G).coeFn_toLp
  filter_upwards [R,T,A,B,ae_actual_depth] with x P Q U V X
  rw [P,Q,U,V]
  unfold compactCurrentRadialWeakWork compactCurrentAngularWeakWork physicalWeightedR physicalWeightedA
  have R0:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have A0:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  field_simp [(sqrt_pos.mpr R0).ne',(sqrt_pos.mpr A0).ne']

theorem actual_compact_dual_current_full_balance {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) {a b eps : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (E : 0<eps) (v : periodicPhysicalClosure H P):
    inner ℝ (compactPhysicalDualCurrent S) v.1+eps*inner ℝ (actualCompactCurrentStateForce S eps)
      (periodicHeightOperator H P v)=0 := by
  obtain ⟨g,L⟩:=periodic_closure_actual_approximants H P v.2
  let w:=fun n:ℕ=>(⟨diskEnergyVector (g n).2.1,periodic_gradient_mem H P (g n).2.1 (g n).2.2⟩:periodicPhysicalClosure H P)
  have V:Tendsto w atTop (𝓝 v):=tendsto_subtype_rng.mpr L
  have N:Tendsto (fun n=>periodicHeightOperator H P (w n)) atTop (𝓝 (periodicHeightOperator H P v)):=
    (periodicHeightOperator H P).continuous.continuousAt.tendsto.comp V
  have T:= ((tendsto_const_nhds (x:=compactPhysicalDualCurrent S)).inner (𝕜:=ℝ) L).add
    (((tendsto_const_nhds (x:=actualCompactCurrentStateForce S eps)).inner (𝕜:=ℝ) N).const_mul eps)
  have Z:Tendsto (fun n=>inner ℝ (compactPhysicalDualCurrent S) (diskEnergyVector (g n).2.1)+
      eps*inner ℝ (actualCompactCurrentStateForce S eps) (periodicHeightOperator H P (w n))) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr
    intro n
    change 0=inner ℝ (compactPhysicalDualCurrent S) (diskEnergyVector (g n).2.1)+
      eps*inner ℝ (actualCompactCurrentStateForce S eps) (periodicHeightOperator H P (w n))
    rw [actual_compact_current_dual_physical_test_pair S (g n).2.1,
      show periodicHeightOperator H P (w n)=diskPhysicalHeightL2 (g n).2.1 from
        periodic_height_operator_actual H P (g n).2.1 (g n).2.2,
      actual_compact_current_state_work S E (g n).2.1]
    exact (actual_compact_current_all_periodic_green S (g n).2.1 (g n).2.2).symm
  exact tendsto_nhds_unique T Z

theorem actual_compact_current_divergence_dual_certificate {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) {a b eps : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (E : 0<eps)
    (B : ∀t∈Ioo (0:ℝ) 1,∀φ,t^2*((J t φ)^2/radialWeight t+(K t φ)^2/angularWeight t)≤1):
    PhysicalAffineQESDualCertificate H P (actualCompactCurrentStateForce S eps) eps (compactPhysicalDualCurrent S):=
  ⟨actual_compact_physical_dual_current_admissible S B,actual_compact_dual_current_full_balance H P S E⟩

theorem actual_compact_current_divergence_entropy_lower_bound {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {a b eps : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (E : 0<eps)
    (B : ∀t∈Ioo (0:ℝ) 1,∀φ,t^2*((J t φ)^2/radialWeight t+(K t φ)^2/angularWeight t)≤1)
    (v : periodicPhysicalClosure H P):
    -actualWeakAreaDualCost (compactPhysicalDualCurrent S)/eps≤
      actualExactWeakGeneralizedEntropy H P (actualCompactCurrentStateEntropy S eps) v eps :=
  actual_affine_qes_dual_lower_bound H P _ E _ (actual_compact_current_divergence_dual_certificate H P S E B) v

#print axioms actual_compact_current_divergence_dual_certificate
#print axioms actual_compact_current_divergence_entropy_lower_bound
end AdS4CFT3.DiskQES.Angular
