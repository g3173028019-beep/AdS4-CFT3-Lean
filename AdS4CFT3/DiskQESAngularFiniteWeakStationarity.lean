import AdS4CFT3.DiskQESAngularModalWeakCancellation
import AdS4CFT3.DiskQESAngularFinitePhysicalEntropy

/-!
# Full measured finite-superposition affine weak stationarity

The true leading finite ordinary harmonic graph and an arbitrary
finite physical output superposition have actual derivative jets.
The full geometric cross density expands as the entire pair sum,
and the affine source term as the corresponding Fourier pair sum.
Every actual incoming/test modal pair cancels by the verified
weak Green identity and exact angular orthogonality. Summing
those finite measured identities yields zero boundary-work
stationarity for the mixed correcting graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι κ : Type*}

theorem finite_bilinear_cross (s : Finset ι) (r : Finset κ)
    (p q : ι→ℝ) (a b : κ→ℝ) (t : ℝ):
    crossDensity t (∑i∈s,p i) (∑i∈s,q i) (∑k∈r,a k) (∑k∈r,b k)=
      ∑i∈s,∑k∈r,crossDensity t (p i) (q i) (a k) (b k) := by
  unfold crossDensity
  simp only [Finset.sum_add_distrib]
  have P:(∑i∈s,∑k∈r,radialWeight t*p i*a k)=radialWeight t*(∑i∈s,p i)*(∑k∈r,a k):=by
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
    rw [←Finset.mul_sum]
  have Q:(∑i∈s,∑k∈r,angularWeight t*q i*b k)=angularWeight t*(∑i∈s,q i)*(∑k∈r,b k):=by
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
    rw [←Finset.mul_sum]
  rw [P,Q]

theorem finite_modal_radial_sum (s : Finset ι) (n : ι→ℕ) (u : ι→ℝ→ℝ)
    (U : ∀i∈s,radialC2 (u i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (finiteGraph s (fun i=>(n i:ℝ)) u) t φ=
      ∑i∈s,harmonicJetR (n i) (deriv (u i)) (t,φ) := by
  rw [finite_graph_radial s (fun i=>(n i:ℝ)) u U T φ]
  unfold finiteRadialJet harmonicJetR wave
  simp only [zero_mul,add_zero]

theorem finite_modal_angular_sum (s : Finset ι) (n : ι→ℕ) (u : ι→ℝ→ℝ) (t φ : ℝ):
    graphAngular (finiteGraph s (fun i=>(n i:ℝ)) u) t φ=
      ∑i∈s,harmonicJetA (n i) (u i) (t,φ) := by
  rw [finite_graph_angular s (fun i=>(n i:ℝ)) u]
  unfold finiteAngularJet harmonicJetA waveFlux wave
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro i I;ring

theorem actual_finite_full_cross_sum (s : Finset ι) (r : Finset κ) (n : ι→ℕ) (m : κ→ℕ)
    (u : ι→ℝ→ℝ) (v : κ→ℝ→ℝ) (U : ∀i∈s,radialC2 (u i)) (V : ∀k∈r,radialC2 (v k)):
    (fun x=>fullCross (measuredGraphR (finiteGraph s (fun i=>(n i:ℝ)) u))
      (measuredGraphA (finiteGraph s (fun i=>(n i:ℝ)) u))
      (measuredGraphR (finiteGraph r (fun k=>(m k:ℝ)) v))
      (measuredGraphA (finiteGraph r (fun k=>(m k:ℝ)) v)) x)
      =ᵐ[diskMeasure] (fun x=>∑i∈s,∑k∈r,modalMeasuredCross (n i) (m k) (u i) (v k) x) := by
  filter_upwards [ae_actual_depth] with x X
  unfold fullCross measuredGraphR measuredGraphA modalMeasuredCross
  rw [finite_modal_radial_sum s n u U X x.2,finite_modal_radial_sum r m v V X x.2,
    finite_modal_angular_sum s n u,finite_modal_angular_sum r m v]
  exact finite_bilinear_cross s r _ _ _ _ _

theorem actual_finite_full_source_sum (s : Finset ι) (r : Finset κ) (n : ι→ℕ) (m : κ→ℕ)
    (j : ι→ℝ→ℝ) (v : κ→ℝ→ℝ) (x : ℝ×ℝ):
    finiteAffineForce s n j x*measuredGraphHeight (finiteGraph r (fun k=>(m k:ℝ)) v) x=
      ∑i∈s,∑k∈r,modalSourcePair (n i) (m k) (j i) (v k) x := by
  unfold finiteAffineForce measuredGraphHeight finiteGraph modalSourcePair
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i I
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k K
  ring

theorem actual_finite_weak_cancellation (s : Finset ι) (r : Finset κ)
    (n : ι→ℕ) (m : κ→ℕ) (j : ι→ℝ→ℝ) (f v : κ→ℝ→ℝ)
    (N : ∀i∈s,2≤n i) (J : ∀i∈s,InteriorSource (j i))
    (S : ∀k∈r,MixedPhysicalModeResponse (m k) (f k) (v k)):
    (∫x,fullCross (measuredGraphR (actualFiniteLeading s n j)) (measuredGraphA (actualFiniteLeading s n j))
      (measuredGraphR (finiteGraph r (fun k=>(m k:ℝ)) v))
      (measuredGraphA (finiteGraph r (fun k=>(m k:ℝ)) v)) x ∂diskMeasure)+
      affineSourceValue (finiteAffineForce s n j) (finiteGraph r (fun k=>(m k:ℝ)) v)=0 := by
  let u:=fun i=>response (n i) (j i)
  let C:=fun i k=>modalMeasuredCross (n i) (m k) (u i) (v k)
  let F:=fun i k=>modalSourcePair (n i) (m k) (j i) (v k)
  have U:∀i∈s,radialC2 (u i):=by
    intro i I
    have P:1<n i:=by have Q:=N i I;omega
    exact response_radial_C2 (by exact_mod_cast P) (J i I)
  have V:∀k∈r,radialC2 (v k):=fun k K=>(S k K).equation.jets
  have IC(i:ι) (I:i∈s) (k:κ) (K:k∈r):Integrable (C i k) diskMeasure:=by
    have P:1<n i:=by have H:=N i I;omega
    exact incoming_modal_cross_integrable P (J i I) (S k K)
  have IF(i:ι) (I:i∈s) (k:κ) (K:k∈r):Integrable (F i k) diskMeasure:=
    incoming_modal_source_pair_integrable (n i) (m k) (J i I) (S k K)
  have H1:Integrable (fun x=>∑i∈s,∑k∈r,C i k x) diskMeasure:=
    integrable_finsetSum s (fun i I=>integrable_finsetSum r (fun k K=>IC i I k K))
  have H2:Integrable (fun x=>∑i∈s,∑k∈r,F i k x) diskMeasure:=
    integrable_finsetSum s (fun i I=>integrable_finsetSum r (fun k K=>IF i I k K))
  have G1:=integral_congr_ae (actual_finite_full_cross_sum s r n m u v U V)
  have G2:=integral_congr_ae (ae_of_all diskMeasure (actual_finite_full_source_sum s r n m j v))
  unfold affineSourceValue actualFiniteLeading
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
  have P:1<n i:=by have H:=N i I;omega
  exact actual_modal_pair_weak_cancellation P (J i I) (S k K)

#print axioms actual_finite_weak_cancellation
end AdS4CFT3.DiskQES.Angular
