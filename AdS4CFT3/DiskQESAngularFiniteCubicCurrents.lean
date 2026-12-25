import AdS4CFT3.DiskQESAngularMixedCubicProjection
import AdS4CFT3.DiskQESNonradialPhysicalHarmonicCorrection

/-!
# Actual cubic physical currents for finite inhomogeneous harmonic sums

The leading graph is a finite superposition of true radial profiles.
The actual geometric radial and angular derivatives are the sums
of the component jets. Its exact gradient norm contains ordered
pair contractions, and the true cubic Euler currents contain every
ordered triple, including mixed modes. Thus the four signed source
channels previously computed are actual interaction terms of the
physical finite graph, not an independent-mode approximation.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
variable {ι : Type*}

def finiteGraph (s : Finset ι) (n : ι→ℝ) (u : ι→ℝ→ℝ) (t φ : ℝ) :=
  ∑i∈s,u i t*cos (n i*φ)

def finiteRadialJet (s : Finset ι) (n : ι→ℝ) (v : ι→ℝ→ℝ) (t φ : ℝ) :=
  ∑i∈s,v i t*cos (n i*φ)

def finiteAngularJet (s : Finset ι) (n : ι→ℝ) (u : ι→ℝ→ℝ) (t φ : ℝ) :=
  -(∑i∈s,n i*u i t*sin (n i*φ))

theorem finite_graph_radial (s : Finset ι) (n : ι→ℝ) (u : ι→ℝ→ℝ)
    (U : ∀i∈s,radialC2 (u i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (finiteGraph s n u) t φ=finiteRadialJet s n (fun i=>deriv (u i)) t φ := by
  have D (i : ι) (I : i∈s):HasDerivAt (fun x=>u i x*cos (n i*φ))
      (deriv (u i) t*cos (n i*φ)) t:=(((U i I) t T).1.hasDerivAt).mul_const _
  exact (HasDerivAt.fun_sum D).deriv

theorem finite_graph_angular (s : Finset ι) (n : ι→ℝ) (u : ι→ℝ→ℝ) (t φ : ℝ):
    graphAngular (finiteGraph s n u) t φ=finiteAngularJet s n u t φ := by
  have D (i : ι) (I : i∈s):HasDerivAt (fun φ=>u i t*cos (n i*φ))
      (-(n i*u i t*sin (n i*φ))) φ:=by
    apply (((hasDerivAt_id' φ).const_mul (n i)).cos.const_mul (u i t)).congr_deriv;ring
  unfold graphAngular finiteGraph finiteAngularJet
  rw [(HasDerivAt.fun_sum D).deriv,Finset.sum_neg_distrib]

theorem finite_pair_norm (s : Finset ι) (n : ι→ℝ) (u v : ι→ℝ→ℝ) (t φ : ℝ):
    K t (finiteRadialJet s n v t φ) (finiteAngularJet s n u t φ)=
      ∑i∈s,∑j∈s,orderedPairNorm (n i) (n j) (u i) (v i) (u j) (v j) t φ := by
  let r:=fun i=>v i t*cos (n i*φ)
  let a:=fun i=>n i*u i t*sin (n i*φ)
  have E:(∑i∈s,∑j∈s,orderedPairNorm (n i) (n j) (u i) (v i) (u j) (v j) t φ)=
      ∑i∈s,∑j∈s,(ang t*r i*r j+a i*a j/ang t):=by
    apply Finset.sum_congr rfl
    intro i I;apply Finset.sum_congr rfl
    intro j J;unfold orderedPairNorm r a;ring
  rw [E]
  simp only [Finset.sum_add_distrib]
  rw [show (∑i∈s,∑j∈s,ang t*r i*r j)=ang t*(∑i∈s,r i)*(∑i∈s,r i) by
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
    rw [←Finset.mul_sum]]
  rw [show (∑i∈s,∑j∈s,a i*a j/ang t)=(∑i∈s,a i)*(∑i∈s,a i)/ang t by
    simp_rw [←Finset.sum_div,←Finset.mul_sum,←Finset.sum_mul]]
  unfold K finiteRadialJet finiteAngularJet r a;ring

theorem actual_finite_graph_norm (s : Finset ι) (n : ι→ℝ) (u : ι→ℝ→ℝ)
    (U : ∀i∈s,radialC2 (u i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphNorm (finiteGraph s n u) t φ=
      ∑i∈s,∑j∈s,orderedPairNorm (n i) (n j) (u i) (deriv (u i)) (u j) (deriv (u j)) t φ := by
  unfold graphNorm
  rw [finite_graph_radial s n u U T φ,finite_graph_angular s n u,finite_pair_norm]

def finiteTripleRadial (s : Finset ι) (n : ι→ℝ) (u v : ι→ℝ→ℝ) (t φ : ℝ) :=
  ∑k∈s,∑i∈s,∑j∈s,orderedRadial (n i) (n j) (n k) (u i) (v i) (u j) (v j) (u k) (v k) t φ

def finiteTripleAngular (s : Finset ι) (n : ι→ℝ) (u v : ι→ℝ→ℝ) (t φ : ℝ) :=
  ∑k∈s,∑i∈s,∑j∈s,orderedAngular (n i) (n j) (n k) (u i) (v i) (u j) (v j) (u k) (v k) t φ

theorem actual_finite_cubic_radial_current (s : Finset ι) (n : ι→ℝ) (u : ι→ℝ→ℝ)
    (U : ∀i∈s,radialC2 (u i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    cubicProfile (fun x=>linearRadial (finiteGraph s n u) x φ) (fun x=>graphNorm (finiteGraph s n u) x φ) t=
      finiteTripleRadial s n u (fun i=>deriv (u i)) t φ := by
  unfold cubicProfile linearRadial finiteTripleRadial
  dsimp only []
  rw [finite_graph_radial s n u U T φ,actual_finite_graph_norm s n u U T φ]
  unfold finiteRadialJet
  let a:=fun k=> -(radialWeight t*deriv (u k) t*cos (n k*φ))
  let q:=fun i j=>orderedPairNorm (n i) (n j) (u i) (deriv (u i)) (u j) (deriv (u j)) t φ
  have H:(∑k∈s,∑i∈s,∑j∈s,orderedRadial (n i) (n j) (n k)
      (u i) (deriv (u i)) (u j) (deriv (u j)) (u k) (deriv (u k)) t φ)=
      (∑k∈s,a k)*(∑i∈s,∑j∈s,q i j)/2:=by
    simp only [orderedRadial,a,q]
    simp_rw [←Finset.sum_div,←Finset.mul_sum,←Finset.sum_mul]
  rw [H]
  unfold a q
  have E:(∑k∈s,-(radialWeight t*deriv (u k) t*cos (n k*φ)))=
      ∑k∈s,(-radialWeight t)*(deriv (u k) t*cos (n k*φ)):=by
    apply Finset.sum_congr rfl;intro k K;ring
  rw [E,←Finset.mul_sum];ring

theorem actual_finite_cubic_angular_current (s : Finset ι) (n : ι→ℝ) (u : ι→ℝ→ℝ)
    (U : ∀i∈s,radialC2 (u i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    cubicProfile (fun x=>linearAngular (finiteGraph s n u) t x) (fun x=>graphNorm (finiteGraph s n u) t x) φ=
      finiteTripleAngular s n u (fun i=>deriv (u i)) t φ := by
  unfold cubicProfile linearAngular finiteTripleAngular
  dsimp only []
  rw [finite_graph_angular s n u,actual_finite_graph_norm s n u U T φ]
  unfold finiteAngularJet
  let a:=fun k=>n k*angularWeight t*u k t*sin (n k*φ)
  let q:=fun i j=>orderedPairNorm (n i) (n j) (u i) (deriv (u i)) (u j) (deriv (u j)) t φ
  have H:(∑k∈s,∑i∈s,∑j∈s,orderedAngular (n i) (n j) (n k)
      (u i) (deriv (u i)) (u j) (deriv (u j)) (u k) (deriv (u k)) t φ)=
      (∑k∈s,a k)*(∑i∈s,∑j∈s,q i j)/2:=by
    simp only [orderedAngular,a,q]
    simp_rw [←Finset.sum_div,←Finset.mul_sum,←Finset.sum_mul]
  rw [H]
  unfold a q
  have E:(∑k∈s,n k*angularWeight t*u k t*sin (n k*φ))=
      ∑k∈s,angularWeight t*(n k*u k t*sin (n k*φ)):=by
    apply Finset.sum_congr rfl;intro k K;ring
  rw [E,←Finset.mul_sum];ring

#print axioms actual_finite_graph_norm
#print axioms actual_finite_cubic_radial_current
#print axioms actual_finite_cubic_angular_current
end AdS4CFT3.DiskQES.Angular
