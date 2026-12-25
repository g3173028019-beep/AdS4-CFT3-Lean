import AdS4CFT3.DiskQESAngularNonnegativeFiniteAssembly
import AdS4CFT3.DiskQESAngularNonnegativeModeWeak
import AdS4CFT3.DiskQESAngularPositiveFiniteWeak

/-!
# True full mixed nonnegative-mode affine weak stationarity

Each actual incoming/test pair uses the appropriate Green
normalization and angular volume. In particular the radial
paired volume is 2π, and radial center height is not required
to be zero. Finite sums now provide weak stationarity for
the whole finite mixed cosine graph including the radial mode.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι κ : Type*}

theorem nonnegative_finite_weak_cancellation (s : Finset ι) (r : Finset κ)
    (n : ι→ℕ) (m : κ→ℕ) (j : ι→ℝ→ℝ) (f v : κ→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i))
    (S : ∀k∈r,MixedPhysicalModeResponse (m k) (f k) (v k)):
    (∫x,fullCross (measuredGraphR (nonnegativeFiniteLeading s n j)) (measuredGraphA (nonnegativeFiniteLeading s n j))
      (measuredGraphR (finiteGraph r (fun k=>(m k:ℝ)) v))
      (measuredGraphA (finiteGraph r (fun k=>(m k:ℝ)) v)) x ∂diskMeasure)+
      affineSourceValue (finiteAffineForce s n j) (finiteGraph r (fun k=>(m k:ℝ)) v)=0 := by
  let u:=fun i=>nonnegativeLeadingResponse (n i) (j i)
  let C:=fun i k=>modalMeasuredCross (n i) (m k) (u i) (v k)
  let F:=fun i k=>modalSourcePair (n i) (m k) (j i) (v k)
  have U:∀i∈s,radialC2 (u i):=by
    intro i I
    exact (actual_nonnegative_leading_mode (n i) (J i I)).physical.equation.jets
  have V:∀k∈r,radialC2 (v k):=fun k K=>(S k K).equation.jets
  have IC(i:ι) (I:i∈s) (k:κ) (K:k∈r):Integrable (C i k) diskMeasure:=by
    exact physical_modal_cross_integrable (actual_nonnegative_leading_mode (n i) (J i I)).physical (S k K)
  have IF(i:ι) (I:i∈s) (k:κ) (K:k∈r):Integrable (F i k) diskMeasure:=
    incoming_modal_source_pair_integrable (n i) (m k) (J i I) (S k K)
  have H1:Integrable (fun x=>∑i∈s,∑k∈r,C i k x) diskMeasure:=
    integrable_finsetSum s (fun i I=>integrable_finsetSum r (fun k K=>IC i I k K))
  have H2:Integrable (fun x=>∑i∈s,∑k∈r,F i k x) diskMeasure:=
    integrable_finsetSum s (fun i I=>integrable_finsetSum r (fun k K=>IF i I k K))
  have G1:=integral_congr_ae (actual_finite_full_cross_sum s r n m u v U V)
  have G2:=integral_congr_ae (ae_of_all diskMeasure (actual_finite_full_source_sum s r n m j v))
  unfold affineSourceValue nonnegativeFiniteLeading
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
  exact nonnegative_mode_weak_cancellation (n i) (J i I) (S k K)



#print axioms nonnegative_finite_weak_cancellation
end AdS4CFT3.DiskQES.Angular
