import AdS4CFT3.DiskQESAngularPhaseModeWeak
import AdS4CFT3.DiskQESAngularActualPhaseFiniteCorrection
import AdS4CFT3.DiskQESAngularNonnegativeFiniteWeak

/-!
# Full finite phase-resolved physical weak stationarity

The actual finite phase graph has literal finite derivative
sums. Its full measured cross term and actual affine source
term are the corresponding ordered pair sums. Every pair
satisfies the phase-resolved physical weak Green identity,
including the zero mode and independent sine components.
The genuine complete correcting graph thereby obeys the
actual affine weak stationarity without a reflection symmetry.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι κ : Type*}

theorem phase_finite_cross_sum (s : Finset ι) (r : Finset κ) (n : ι→ℕ) (m : κ→ℕ)
    (α : ι→ℝ) (β : κ→ℝ) (u : ι→ℝ→ℝ) (v : κ→ℝ→ℝ)
    (U : ∀i∈s,radialC2 (u i)) (V : ∀k∈r,radialC2 (v k)):
    (fun x=>fullCross (measuredGraphR (phaseFiniteGraph s n α u))
      (measuredGraphA (phaseFiniteGraph s n α u))
      (measuredGraphR (phaseFiniteGraph r m β v))
      (measuredGraphA (phaseFiniteGraph r m β v)) x)
      =ᵐ[diskMeasure] (fun x=>∑i∈s,∑k∈r,phaseMeasuredCross (n i) (m k) (α i) (β k) (u i) (v k) x) := by
  filter_upwards [ae_actual_depth] with x X
  unfold fullCross measuredGraphR measuredGraphA phaseMeasuredCross
  rw [phase_finite_graph_radial s n α u U X x.2,phase_finite_graph_radial r m β v V X x.2,
    phase_finite_graph_angular,phase_finite_graph_angular]
  exact finite_bilinear_cross s r _ _ _ _ _

theorem phase_finite_source_sum (s : Finset ι) (r : Finset κ) (n : ι→ℕ) (m : κ→ℕ)
    (α : ι→ℝ) (β : κ→ℝ) (j : ι→ℝ→ℝ) (v : κ→ℝ→ℝ) (x : ℝ×ℝ):
    phaseFiniteAffineForce s n α j x*measuredGraphHeight (phaseFiniteGraph r m β v) x=
      ∑i∈s,∑k∈r,phaseSourcePair (n i) (m k) (α i) (β k) (j i) (v k) x := by
  unfold phaseFiniteAffineForce measuredGraphHeight phaseFiniteGraph phaseSourcePair
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i I
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k K;ring

theorem phase_finite_weak_cancellation (s : Finset ι) (r : Finset κ)
    (n : ι→ℕ) (m : κ→ℕ) (α : ι→ℝ) (β : κ→ℝ) (j : ι→ℝ→ℝ) (f v : κ→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i))
    (S : ∀k∈r,MixedPhysicalModeResponse (m k) (f k) (v k)):
    (∫x,fullCross (measuredGraphR (phaseFiniteLeading s n α j)) (measuredGraphA (phaseFiniteLeading s n α j))
      (measuredGraphR (phaseFiniteGraph r m β v)) (measuredGraphA (phaseFiniteGraph r m β v)) x ∂diskMeasure)+
      affineSourceValue (phaseFiniteAffineForce s n α j) (phaseFiniteGraph r m β v)=0 := by
  let u:=fun i=>nonnegativeLeadingResponse (n i) (j i)
  let C:=fun i k=>phaseMeasuredCross (n i) (m k) (α i) (β k) (u i) (v k)
  let F:=fun i k=>phaseSourcePair (n i) (m k) (α i) (β k) (j i) (v k)
  have U:∀i∈s,radialC2 (u i):=fun i I=>(actual_nonnegative_leading_mode (n i) (J i I)).physical.equation.jets
  have V:∀k∈r,radialC2 (v k):=fun k K=>(S k K).equation.jets
  have IC(i:ι) (I:i∈s) (k:κ) (K:k∈r):Integrable (C i k) diskMeasure:=
    phase_modal_cross_integrable (actual_nonnegative_leading_mode (n i) (J i I)).physical (S k K) (α i) (β k)
  have IF(i:ι) (I:i∈s) (k:κ) (K:k∈r):Integrable (F i k) diskMeasure:=
    phase_modal_source_integrable (n i) (m k) (α i) (β k) (J i I) (S k K)
  have G1:=integral_congr_ae (phase_finite_cross_sum s r n m α β u v U V)
  have G2:=integral_congr_ae (ae_of_all diskMeasure (phase_finite_source_sum s r n m α β j v))
  unfold affineSourceValue phaseFiniteLeading
  rw [G1,G2]
  have D1:(∫x,∑i∈s,∑k∈r,C i k x ∂diskMeasure)=∑i∈s,∑k∈r,∫x,C i k x ∂diskMeasure:=by
    rw [integral_finsetSum s (fun i I=>integrable_finsetSum r (fun k K=>IC i I k K))]
    apply Finset.sum_congr rfl;intro i I
    exact integral_finsetSum r (fun k K=>IC i I k K)
  have D2:(∫x,∑i∈s,∑k∈r,F i k x ∂diskMeasure)=∑i∈s,∑k∈r,∫x,F i k x ∂diskMeasure:=by
    rw [integral_finsetSum s (fun i I=>integrable_finsetSum r (fun k K=>IF i I k K))]
    apply Finset.sum_congr rfl;intro i I
    exact integral_finsetSum r (fun k K=>IF i I k K)
  change (∫x,∑i∈s,∑k∈r,C i k x ∂diskMeasure)+(∫x,∑i∈s,∑k∈r,F i k x ∂diskMeasure)=0
  rw [D1,D2,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero;intro i I
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero;intro k K
  exact phase_mode_weak_cancellation (n i) (α i) (β k) (J i I) (S k K)

#print axioms phase_finite_weak_cancellation
end AdS4CFT3.DiskQES.Angular
