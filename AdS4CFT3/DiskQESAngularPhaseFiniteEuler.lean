import AdS4CFT3.DiskQESAngularPhaseFiniteCurrents
import AdS4CFT3.DiskQESAngularNonnegativeFiniteAssembly

/-!
# Literal full cubic Euler source decomposition for independent phases

Differentiating the true phase-resolved finite currents gives
the full ordered triple and four signed-band source expansion.
The change from a signed mode to its absolute Green frequency
simultaneously changes the phase sign when needed. A negative
output frequency is therefore not spuriously identified with
the same unreflected angular phase.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

def mixedSignedPhase (α β γ : ℝ) (b : Fin 4) :=
  if b=0 then α+β+γ else if b=1 then α+β-γ else if b=2 then α-β+γ else α-β-γ

def mixedIndexPhase (n : ι→ℕ) (α : ι→ℝ) (a : MixedIndex ι) :=
  physicalBandPhase (mixedBandInt (n a.2.1) (n a.2.2.1) (n a.1) a.2.2.2)
    (mixedSignedPhase (α a.2.1) (α a.2.2.1) (α a.1) a.2.2.2)

theorem phased_pair_band_sum (n m k : ℕ) (α β γ : ℝ) (u v z : ℝ→ℝ) (t φ : ℝ):
    (∑b:Fin 4,positiveBandSource n m k u v z b t*
      cos ((mixedBandFreq n m k b:ℝ)*φ+
        physicalBandPhase (mixedBandInt n m k b) (mixedSignedPhase α β γ b)))=
      positiveMaxSource n m k u v z t*cos (((n:ℝ)+m+k)*φ+(α+β+γ))+
      positiveMinusSource n m k u v z t*cos (((n:ℝ)+m-k)*φ+(α+β-γ))+
      positiveAltPlusSource n m k u v z t*cos (((n:ℝ)-m+k)*φ+(α-β+γ))+
      positiveAltMinusSource n m k u v z t*cos (((n:ℝ)-m-k)*φ+(α-β-γ)) := by
  simp_rw [mixedBandFreq,signed_phased_cosine]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  norm_num [mixedBandInt,positiveBandSource,mixedSignedPhase]
  ring

theorem phased_radial_profile_diff (n m k α β γ : ℝ) {u v z : ℝ→ℝ}
    (U : radialC2 u) (V : radialC2 v) (Z : radialC2 z) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    DifferentiableAt ℝ (fun x=>phasedRadial n m k α β γ u (deriv u) v (deriv v) z (deriv z) x φ) t := by
  obtain ⟨D,C⟩:=mixed_radial_coefficients_diff n m k U V Z T
  have F:DifferentiableAt ℝ (fun x=>mixedMaxRadial n m k u (deriv u) v (deriv v) z (deriv z) x*cos ((n+m+k)*φ+(α+β+γ))+
      mixedMaxRadial n m k u (deriv u) v (deriv v) z (deriv z) x*cos ((n+m-k)*φ+(α+β-γ))+
      mixedAltRadial n m k u (deriv u) v (deriv v) z (deriv z) x*cos ((n-m+k)*φ+(α-β+γ))+
      mixedAltRadial n m k u (deriv u) v (deriv v) z (deriv z) x*cos ((n-m-k)*φ+(α-β-γ))) t:=by
    exact (((D.mul_const _).add (D.mul_const _)).add (C.mul_const _)).add (C.mul_const _)
  apply F.congr_of_eventuallyEq
  exact Eventually.of_forall fun x=>phased_radial_fourier n m k α β γ u (deriv u) v (deriv v) z (deriv z) x φ

theorem phased_angular_profile_diff (n m k α β γ : ℝ) (u v a b e f : ℝ→ℝ) (t φ : ℝ):
    DifferentiableAt ℝ (phasedAngular n m k α β γ u v a b e f t) φ := by
  unfold phasedAngular phasedPairNorm;fun_prop

theorem phase_finite_cubic_euler_sources (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (u : ι→ℝ→ℝ)
    (U : ∀i∈s,radialC2 (u i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    cubicGraphEuler (phaseFiniteGraph s n α u) t φ=
      ∑a∈mixedIndices s,positiveBandSource (n a.2.1) (n a.2.2.1) (n a.1)
        (u a.2.1) (u a.2.2.1) (u a.1) a.2.2.2 t*
        cos ((mixedIndexFreq n a:ℝ)*φ+mixedIndexPhase n α a) := by
  let R:=fun k i j x=>phasedRadial (n i) (n j) (n k) (α i) (α j) (α k)
    (u i) (deriv (u i)) (u j) (deriv (u j)) (u k) (deriv (u k)) x φ
  let A:=fun k i j x=>phasedAngular (n i) (n j) (n k) (α i) (α j) (α k)
    (u i) (deriv (u i)) (u j) (deriv (u j)) (u k) (deriv (u k)) t x
  have RD (k i j : ι) (K : k∈s) (I : i∈s) (J : j∈s):HasDerivAt (R k i j) (deriv (R k i j) t) t:=
    (phased_radial_profile_diff (n i) (n j) (n k) (α i) (α j) (α k) (U i I) (U j J) (U k K) T φ).hasDerivAt
  have AD (k i j : ι):HasDerivAt (A k i j) (deriv (A k i j) φ) φ:=
    (phased_angular_profile_diff (n i) (n j) (n k) (α i) (α j) (α k) (u i) (deriv (u i)) (u j) (deriv (u j)) (u k) (deriv (u k)) t φ).hasDerivAt
  have H:HasDerivAt (fun x=>phaseTripleRadial s n α u x φ)
      (∑k∈s,∑i∈s,∑j∈s,deriv (R k i j) t) t:=
    HasDerivAt.fun_sum (fun k K=>HasDerivAt.fun_sum (fun i I=>HasDerivAt.fun_sum (fun j J=>RD k i j K I J)))
  have L:HasDerivAt (phaseTripleAngular s n α u t)
      (∑k∈s,∑i∈s,∑j∈s,deriv (A k i j) φ) φ:=
    HasDerivAt.fun_sum (fun k K=>HasDerivAt.fun_sum (fun i I=>HasDerivAt.fun_sum (fun j J=>AD k i j)))
  have H0:HasDerivAt (cubicProfile (fun x=>linearRadial (phaseFiniteGraph s n α u) x φ)
      (fun x=>graphNorm (phaseFiniteGraph s n α u) x φ))
      (∑k∈s,∑i∈s,∑j∈s,deriv (R k i j) t) t:=by
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact phase_finite_cubic_radial_current s n α u U X φ
  have L0:HasDerivAt (cubicProfile (linearAngular (phaseFiniteGraph s n α u) t) (graphNorm (phaseFiniteGraph s n α u) t))
      (∑k∈s,∑i∈s,∑j∈s,deriv (A k i j) φ) φ:=by
    apply L.congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>phase_finite_cubic_angular_current s n α u U T x
  unfold cubicGraphEuler
  rw [H0.deriv,L0.deriv]
  simp_rw [←Finset.sum_add_distrib]
  unfold mixedIndices mixedIndexFreq mixedIndexPhase
  simp only [Finset.product_eq_sprod,Finset.sum_product]
  apply Finset.sum_congr rfl;intro k K
  apply Finset.sum_congr rfl;intro i I
  apply Finset.sum_congr rfl;intro j J
  obtain ⟨D,E⟩:=mixed_radial_coefficients_diff (n i) (n j) (n k) (U i I) (U j J) (U k K) T
  rw [phased_pair_band_sum]
  unfold R A positiveMaxSource positiveMinusSource positiveAltPlusSource positiveAltMinusSource
  exact phased_cubic_euler_fourier (n i) (n j) (n k) (α i) (α j) (α k)
    (u i) (deriv (u i)) (u j) (deriv (u j)) (u k) (deriv (u k)) D E φ

#print axioms phased_pair_band_sum
#print axioms phase_finite_cubic_euler_sources
end AdS4CFT3.DiskQES.Angular
