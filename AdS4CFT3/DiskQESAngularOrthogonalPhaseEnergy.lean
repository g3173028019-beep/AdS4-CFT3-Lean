import AdS4CFT3.DiskQESAngularModeResolventEstimate

/-!
# Exact physical quadratic energy of orthogonal real Fourier modes

Distinct integer frequencies, or two equal positive modes
whose phases differ by a right angle, have zero full-disk
cross energy. For each positive physical Green mode the
self-pair is π times its genuine radial weighted energy.
Thus a finite real Fourier superposition with orthogonal
angular components has exactly the sum of the true radial
energies with factor π/2. This is the physical Parseval
identity needed for an infinite finite-energy leading
response rather than only uniform height convergence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

def OrthogonalPhaseFamily (n : ι→ℕ) (α : ι→ℝ) : Prop :=
  ∀i k, i≠k → n i≠n k ∨ cos (α i-α k)=0

theorem phase_cross_orthogonal {n m : ℕ} (N : 0<n) (α β : ℝ)
    {j f u v : ℝ→ℝ} (U : MixedPhysicalModeResponse n j u) (V : MixedPhysicalModeResponse m f v)
    (E : n≠m ∨ cos (α-β)=0):
    (∫x,phaseMeasuredCross n m α β u v x ∂diskMeasure)=0 := by
  have A:=phase_modal_cross_integrable U V α β
  have B:=physical_modal_cross_integrable U V
  rw [phase_cross_disk_rescale n m α β u v A B]
  rcases E with E|E
  · rw [modal_cross_zero_unmatched N E u v B,mul_zero]
  · unfold phaseRelativeWeight
    rw [if_neg N.ne',E,zero_mul]

theorem phase_cross_self_energy {n : ℕ} (N : 0<n) (α : ℝ) {j u : ℝ→ℝ}
    (U : MixedPhysicalModeResponse n j u):
    (∫x,phaseMeasuredCross n n α α u u x ∂diskMeasure)=π*actualModeEnergy n u := by
  have A:=phase_modal_cross_integrable U U α α
  have B:=physical_modal_cross_integrable U U
  rw [phase_cross_disk_rescale n n α α u u A B,mode_weak_pair_projection N u u B]
  unfold phaseRelativeWeight actualModeEnergy
  rw [if_neg N.ne',sub_self,cos_zero,one_mul]

theorem phase_finite_orthogonal_energy (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j u : ι→ℝ→ℝ)
    (N : ∀i∈s,0<n i) (O : OrthogonalPhaseFamily n α)
    (U : ∀i∈s,MixedPhysicalModeResponse (n i) (j i) (u i)):
    graphQuadValue (phaseFiniteGraph s n α u)=π/2*(∑i∈s,actualModeEnergy (n i) (u i)) := by
  classical
  let h:=phaseFiniteGraph s n α u
  let F:=fun i k=>phaseMeasuredCross (n i) (n k) (α i) (α k) (u i) (u k)
  have V:∀i∈s,radialC2 (u i):=fun i I=>(U i I).equation.jets
  have E:=integral_congr_ae (phase_finite_cross_sum s s n n α α u u V V)
  change (∫x,fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR h) (measuredGraphA h) x ∂diskMeasure)=
    ∫x,∑i∈s,∑k∈s,F i k x ∂diskMeasure at E
  change graphCrossValue h h= _ at E
  rw [graph_cross_self h] at E
  have A (i:ι) (I:i∈s) (k:ι) (K:k∈s):Integrable (F i k) diskMeasure:=
    phase_modal_cross_integrable (U i I) (U k K) (α i) (α k)
  have D:(∫x,∑i∈s,∑k∈s,F i k x ∂diskMeasure)=∑i∈s,∑k∈s,∫x,F i k x ∂diskMeasure:=by
    rw [integral_finsetSum s (fun i I=>integrable_finsetSum s (fun k K=>A i I k K))]
    apply Finset.sum_congr rfl;intro i I
    exact integral_finsetSum s (fun k K=>A i I k K)
  have B (i:ι) (I:i∈s):
      (∑k∈s,∫x,F i k x ∂diskMeasure)=π*actualModeEnergy (n i) (u i):=by
    rw [Finset.sum_eq_single i]
    · exact phase_cross_self_energy (N i I) (α i) (U i I)
    · intro k K H
      exact phase_cross_orthogonal (N i I) (α i) (α k) (U i I) (U k K) (O i k (Ne.symm H))
    · exact fun H=>False.elim (H I)
  rw [D] at E
  have T:(∑i∈s,∑k∈s,∫x,F i k x ∂diskMeasure)=π*(∑i∈s,actualModeEnergy (n i) (u i)):=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl B
  rw [T] at E
  change graphQuadValue h=π/2*(∑i∈s,actualModeEnergy (n i) (u i))
  linarith only [E]

theorem positive_finite_orthogonal_resolvent_energy (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,0<n i) (O : OrthogonalPhaseFamily n α) (J : ∀i∈s,InteriorSource (j i)):
    graphQuadValue (phaseFiniteGraph s n α (fun i=>positiveLeadingResponse (n i) (j i)))≤
      π/8*(∑i∈s,radialL2Sq (j i)/(n i:ℝ)^2) := by
  rw [phase_finite_orthogonal_energy s n α j _ N O (fun i I=>(actual_positive_leading_mode (N i I) (J i I)).physical)]
  have H:(∑i∈s,actualModeEnergy (n i) (positiveLeadingResponse (n i) (j i)))≤
      ∑i∈s,radialL2Sq (j i)/(4*(n i:ℝ)^2):=Finset.sum_le_sum fun i I=>mode_resolvent_energy_bound (N i I) (J i I)
  apply (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i I;ring

#print axioms phase_finite_orthogonal_energy
#print axioms positive_finite_orthogonal_resolvent_energy
end AdS4CFT3.DiskQES.Angular
