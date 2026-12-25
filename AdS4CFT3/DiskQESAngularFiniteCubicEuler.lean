import AdS4CFT3.DiskQESAngularFiniteCubicCurrents
import AdS4CFT3.DiskQESAngularCubicSourceRimJet

/-!
# Actual finite-superposition cubic Euler source as an ordered triple sum

The finite leading graph has component C² radial profiles. Its
actual cubic physical currents expand into all ordered triples.
Differentiate the finite sums and their genuine spatial coefficient
jets before projecting the four signed frequency bands. This
derives the actual nonlinear cubic geometric Euler source for
a finite inhomogeneous graph, rather than merely a formal polynomial
for independent harmonic modes.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT Renyi.Disk
variable {ι : Type*}

theorem mixed_radial_coefficients_diff (n m k : ℝ) {u a e : ℝ→ℝ}
    (U : radialC2 u) (A : radialC2 a) (E : radialC2 e) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    DifferentiableAt ℝ (mixedMaxRadial n m k u (deriv u) a (deriv a) e (deriv e)) t ∧
      DifferentiableAt ℝ (mixedAltRadial n m k u (deriv u) a (deriv a) e (deriv e)) t := by
  have P:DifferentiableAt ℝ radialWeight t:=(jacobi_radial_weight_d T).differentiableAt
  have G:DifferentiableAt ℝ ang t:=by unfold ang;fun_prop
  have U0:=(U t T).1
  have U1:=(U t T).2
  have A0:=(A t T).1
  have A1:=(A t T).2
  have E1:=(E t T).2
  have F:=((G.mul U1).mul A1)
  have H:=(((U0.const_mul (n*m)).mul A0).div G (ang_pos T).ne')
  have L:=(P.mul E1).neg
  constructor
  · apply ((L.mul (F.sub H)).div_const 8).congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>by unfold mixedMaxRadial mixedPairSum;simp only [Pi.mul_apply,Pi.neg_apply,Pi.sub_apply,Pi.div_apply];ring
  · apply ((L.mul (F.add H)).div_const 8).congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>by unfold mixedAltRadial mixedPairDifference;simp only [Pi.mul_apply,Pi.neg_apply,Pi.add_apply,Pi.div_apply];ring

theorem ordered_radial_profile_diff (n m k : ℝ) {u a e : ℝ→ℝ}
    (U : radialC2 u) (A : radialC2 a) (E : radialC2 e) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    DifferentiableAt ℝ (fun x=>orderedRadial n m k u (deriv u) a (deriv a) e (deriv e) x φ) t := by
  obtain ⟨D,C⟩:=mixed_radial_coefficients_diff n m k U A E T
  have H:=(((D.mul_const (cos ((n+m+k)*φ))).add (D.mul_const (cos ((n+m-k)*φ)))).add
    (C.mul_const (cos ((n-m+k)*φ)))).add (C.mul_const (cos ((n-m-k)*φ)))
  apply H.congr_of_eventuallyEq
  exact Eventually.of_forall fun x=>ordered_radial_fourier n m k u (deriv u) a (deriv a) e (deriv e) x φ

theorem ordered_angular_profile_diff (n m k : ℝ) (u v a b e f : ℝ→ℝ) (t φ : ℝ):
    DifferentiableAt ℝ (orderedAngular n m k u v a b e f t) φ := by
  unfold orderedAngular orderedPairNorm
  fun_prop

def finiteTripleEulerSources (s : Finset ι) (n : ι→ℝ) (u v : ι→ℝ→ℝ) (t φ : ℝ) :=
  ∑k∈s,∑i∈s,∑j∈s,(
    mixedMaxSource (n i) (n j) (n k) (u i) (v i) (u j) (v j) (u k) (v k) t*cos ((n i+n j+n k)*φ)+
    mixedMinusSource (n i) (n j) (n k) (u i) (v i) (u j) (v j) (u k) (v k) t*cos ((n i+n j-n k)*φ)+
    mixedDifferencePlusSource (n i) (n j) (n k) (u i) (v i) (u j) (v j) (u k) (v k) t*cos ((n i-n j+n k)*φ)+
    mixedDifferenceMinusSource (n i) (n j) (n k) (u i) (v i) (u j) (v j) (u k) (v k) t*cos ((n i-n j-n k)*φ))

theorem actual_finite_cubic_euler_sources (s : Finset ι) (n : ι→ℝ) (u : ι→ℝ→ℝ)
    (U : ∀i∈s,radialC2 (u i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    cubicGraphEuler (finiteGraph s n u) t φ=finiteTripleEulerSources s n u (fun i=>deriv (u i)) t φ := by
  let R:=fun k i j x=>orderedRadial (n i) (n j) (n k) (u i) (deriv (u i)) (u j) (deriv (u j)) (u k) (deriv (u k)) x φ
  let A:=fun k i j x=>orderedAngular (n i) (n j) (n k) (u i) (deriv (u i)) (u j) (deriv (u j)) (u k) (deriv (u k)) t x
  have RD (k i j : ι) (K : k∈s) (I : i∈s) (J : j∈s):HasDerivAt (R k i j) (deriv (R k i j) t) t:=
    (ordered_radial_profile_diff (n i) (n j) (n k) (U i I) (U j J) (U k K) T φ).hasDerivAt
  have AD (k i j : ι):HasDerivAt (A k i j) (deriv (A k i j) φ) φ:=
    (ordered_angular_profile_diff (n i) (n j) (n k) (u i) (deriv (u i)) (u j) (deriv (u j)) (u k) (deriv (u k)) t φ).hasDerivAt
  have H:HasDerivAt (fun x=>finiteTripleRadial s n u (fun i=>deriv (u i)) x φ)
      (∑k∈s,∑i∈s,∑j∈s,deriv (R k i j) t) t:=
    HasDerivAt.fun_sum (fun k K=>HasDerivAt.fun_sum (fun i I=>HasDerivAt.fun_sum (fun j J=>RD k i j K I J)))
  have L:HasDerivAt (finiteTripleAngular s n u (fun i=>deriv (u i)) t)
      (∑k∈s,∑i∈s,∑j∈s,deriv (A k i j) φ) φ:=
    HasDerivAt.fun_sum (fun k K=>HasDerivAt.fun_sum (fun i I=>HasDerivAt.fun_sum (fun j J=>AD k i j)))
  have H0:HasDerivAt (cubicProfile (fun x=>linearRadial (finiteGraph s n u) x φ)
      (fun x=>graphNorm (finiteGraph s n u) x φ))
      (∑k∈s,∑i∈s,∑j∈s,deriv (R k i j) t) t:=by
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact actual_finite_cubic_radial_current s n u U X φ
  have L0:HasDerivAt (cubicProfile (linearAngular (finiteGraph s n u) t) (graphNorm (finiteGraph s n u) t))
      (∑k∈s,∑i∈s,∑j∈s,deriv (A k i j) φ) φ:=by
    apply L.congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>actual_finite_cubic_angular_current s n u U T x
  unfold cubicGraphEuler finiteTripleEulerSources
  rw [H0.deriv,L0.deriv]
  simp_rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k K;apply Finset.sum_congr rfl
  intro i I;apply Finset.sum_congr rfl
  intro j J
  obtain ⟨D,E⟩:=mixed_radial_coefficients_diff (n i) (n j) (n k) (U i I) (U j J) (U k K) T
  unfold R A
  exact ordered_cubic_euler_fourier (n i) (n j) (n k) (u i) (deriv (u i)) (u j) (deriv (u j))
    (u k) (deriv (u k)) D E φ

#print axioms actual_finite_cubic_euler_sources
end AdS4CFT3.DiskQES.Angular
