import AdS4CFT3.DiskQESAngularPhaseResponseEquation
import AdS4CFT3.DiskQESAngularPhaseCubicProjection

/-!
# True finite arbitrary-phase cubic currents

The actual spatial graph norm is its complete ordered
two-mode product, and the true nonlinear cubic currents are
all ordered triples with independent angular phases.
Neither a separated-mode approximation nor a single common
rotation is assumed. Thus this includes simultaneous
independent sine and cosine components.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
variable {ι : Type*}

def phaseTripleRadial (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (u : ι→ℝ→ℝ) (t φ : ℝ) :=
  ∑k∈s,∑i∈s,∑j∈s,phasedRadial (n i) (n j) (n k) (α i) (α j) (α k)
    (u i) (deriv (u i)) (u j) (deriv (u j)) (u k) (deriv (u k)) t φ

def phaseTripleAngular (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (u : ι→ℝ→ℝ) (t φ : ℝ) :=
  ∑k∈s,∑i∈s,∑j∈s,phasedAngular (n i) (n j) (n k) (α i) (α j) (α k)
    (u i) (deriv (u i)) (u j) (deriv (u j)) (u k) (deriv (u k)) t φ

theorem phase_finite_graph_norm (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (u : ι→ℝ→ℝ)
    (U : ∀i∈s,radialC2 (u i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphNorm (phaseFiniteGraph s n α u) t φ=
      ∑i∈s,∑j∈s,phasedPairNorm (n i) (n j) ((n i:ℝ)*φ+α i) ((n j:ℝ)*φ+α j)
        (u i) (deriv (u i)) (u j) (deriv (u j)) t := by
  let r:=fun i=>phaseModeR (n i) (α i) (u i) (t,φ)
  let a:=fun i=>phaseModeA (n i) (α i) (u i) (t,φ)
  unfold graphNorm
  rw [phase_finite_graph_radial s n α u U T φ,phase_finite_graph_angular]
  change K t (∑i∈s,r i) (∑i∈s,a i)=_
  have E:(∑i∈s,∑j∈s,phasedPairNorm (n i) (n j) ((n i:ℝ)*φ+α i) ((n j:ℝ)*φ+α j)
        (u i) (deriv (u i)) (u j) (deriv (u j)) t)=
      ∑i∈s,∑j∈s,(ang t*r i*r j+a i*a j/ang t):=by
    apply Finset.sum_congr rfl;intro i I
    apply Finset.sum_congr rfl;intro j J
    unfold phasedPairNorm r a phaseModeR phaseModeA;ring
  rw [E];simp only [Finset.sum_add_distrib]
  rw [show (∑i∈s,∑j∈s,ang t*r i*r j)=ang t*(∑i∈s,r i)*(∑i∈s,r i) by
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
    rw [←Finset.mul_sum]]
  rw [show (∑i∈s,∑j∈s,a i*a j/ang t)=(∑i∈s,a i)*(∑i∈s,a i)/ang t by
    simp_rw [←Finset.sum_div,←Finset.mul_sum,←Finset.sum_mul]]
  unfold K;ring

theorem phase_finite_cubic_radial_current (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (u : ι→ℝ→ℝ)
    (U : ∀i∈s,radialC2 (u i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    cubicProfile (fun x=>linearRadial (phaseFiniteGraph s n α u) x φ) (fun x=>graphNorm (phaseFiniteGraph s n α u) x φ) t=
      phaseTripleRadial s n α u t φ := by
  let a:=fun k=> -(radialWeight t*phaseModeR (n k) (α k) (u k) (t,φ))
  let q:=fun i j=>phasedPairNorm (n i) (n j) ((n i:ℝ)*φ+α i) ((n j:ℝ)*φ+α j)
    (u i) (deriv (u i)) (u j) (deriv (u j)) t
  unfold cubicProfile linearRadial
  dsimp only []
  rw [phase_finite_graph_radial s n α u U T φ,phase_finite_graph_norm s n α u U T φ]
  have H:phaseTripleRadial s n α u t φ=(∑k∈s,a k)*(∑i∈s,∑j∈s,q i j)/2:=by
    unfold phaseTripleRadial
    have E:(∑k∈s,∑i∈s,∑j∈s,phasedRadial (n i) (n j) (n k) (α i) (α j) (α k)
        (u i) (deriv (u i)) (u j) (deriv (u j)) (u k) (deriv (u k)) t φ)=
        ∑k∈s,∑i∈s,∑j∈s,a k*q i j/2:=by
      apply Finset.sum_congr rfl;intro k K
      apply Finset.sum_congr rfl;intro i I
      apply Finset.sum_congr rfl;intro j J
      unfold phasedRadial a q phaseModeR;ring
    rw [E];simp_rw [←Finset.sum_div,←Finset.mul_sum,←Finset.sum_mul]
  rw [H]
  unfold a q
  have E:(∑k∈s,-(radialWeight t*phaseModeR (n k) (α k) (u k) (t,φ)))=
      ∑k∈s,(-radialWeight t)*phaseModeR (n k) (α k) (u k) (t,φ):=by
    apply Finset.sum_congr rfl;intro k K;ring
  rw [E,←Finset.mul_sum];ring

theorem phase_finite_cubic_angular_current (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (u : ι→ℝ→ℝ)
    (U : ∀i∈s,radialC2 (u i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    cubicProfile (fun x=>linearAngular (phaseFiniteGraph s n α u) t x) (fun x=>graphNorm (phaseFiniteGraph s n α u) t x) φ=
      phaseTripleAngular s n α u t φ := by
  let a:=fun k=> -(angularWeight t*phaseModeA (n k) (α k) (u k) (t,φ))
  let q:=fun i j=>phasedPairNorm (n i) (n j) ((n i:ℝ)*φ+α i) ((n j:ℝ)*φ+α j)
    (u i) (deriv (u i)) (u j) (deriv (u j)) t
  unfold cubicProfile linearAngular
  dsimp only []
  rw [phase_finite_graph_angular,phase_finite_graph_norm s n α u U T φ]
  have H:phaseTripleAngular s n α u t φ=(∑k∈s,a k)*(∑i∈s,∑j∈s,q i j)/2:=by
    unfold phaseTripleAngular
    have E:(∑k∈s,∑i∈s,∑j∈s,phasedAngular (n i) (n j) (n k) (α i) (α j) (α k)
        (u i) (deriv (u i)) (u j) (deriv (u j)) (u k) (deriv (u k)) t φ)=
        ∑k∈s,∑i∈s,∑j∈s,a k*q i j/2:=by
      apply Finset.sum_congr rfl;intro k K
      apply Finset.sum_congr rfl;intro i I
      apply Finset.sum_congr rfl;intro j J
      unfold phasedAngular a q phaseModeA;ring
    rw [E];simp_rw [←Finset.sum_div,←Finset.mul_sum,←Finset.sum_mul]
  rw [H]
  unfold a q
  have E:(∑k∈s,-(angularWeight t*phaseModeA (n k) (α k) (u k) (t,φ)))=
      ∑k∈s,(-angularWeight t)*phaseModeA (n k) (α k) (u k) (t,φ):=by
    apply Finset.sum_congr rfl;intro k K;ring
  rw [E,←Finset.mul_sum];ring

#print axioms phase_finite_graph_norm
#print axioms phase_finite_cubic_radial_current
#print axioms phase_finite_cubic_angular_current
end AdS4CFT3.DiskQES.Angular
