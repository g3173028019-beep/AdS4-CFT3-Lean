import AdS4CFT3.DiskQESAngularFiniteCorrectedResidual

/-!
# Assembly of the actual finite mixed Euler source and proper inverse bands

An actual leading ordinary-mode superposition has finitely many
ordered triples and four signed bands per triple. Project the
signed frequency to its absolute nonnegative integer (cosine is
even); its source coefficient remains exactly the signed-divergence
coefficient already derived. Each band has its true output kernel
contract, including zero and exceptional dipole. This constructs
a physically correcting finite graph with actual cubic residual
cancellation, once all actual mixed source endpoint contracts
have been proved.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_mixed_sources_actual_derivative (n m k : ℝ) {j l h : ℝ→ℝ}
    (J : InteriorSource j) (L : InteriorSource l) (H : InteriorSource h) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    actualMixedMax n m k j l h t=mixedMaxSource n m k (response n j) (deriv (response n j))
      (response m l) (deriv (response m l)) (response k h) (deriv (response k h)) t ∧
    actualMixedMinus n m k j l h t=mixedMinusSource n m k (response n j) (deriv (response n j))
      (response m l) (deriv (response m l)) (response k h) (deriv (response k h)) t ∧
    actualMixedAltPlus n m k j l h t=mixedDifferencePlusSource n m k (response n j) (deriv (response n j))
      (response m l) (deriv (response m l)) (response k h) (deriv (response k h)) t ∧
    actualMixedAltMinus n m k j l h t=mixedDifferenceMinusSource n m k (response n j) (deriv (response n j))
      (response m l) (deriv (response m l)) (response k h) (deriv (response k h)) t := by
  have A:mixedMaxRadial n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
      (response k h) (responseSlope k h)=ᶠ[𝓝 t]
      mixedMaxRadial n m k (response n j) (deriv (response n j)) (response m l) (deriv (response m l))
        (response k h) (deriv (response k h)):=by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    unfold mixedMaxRadial mixedPairSum
    rw [(response_deriv n J X).deriv,(response_deriv m L X).deriv,(response_deriv k H X).deriv]
  have B:mixedAltRadial n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
      (response k h) (responseSlope k h)=ᶠ[𝓝 t]
      mixedAltRadial n m k (response n j) (deriv (response n j)) (response m l) (deriv (response m l))
        (response k h) (deriv (response k h)):=by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    unfold mixedAltRadial mixedPairDifference
    rw [(response_deriv n J X).deriv,(response_deriv m L X).deriv,(response_deriv k H X).deriv]
  have C:mixedMaxAngular n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
      (response k h) (responseSlope k h) t=
      mixedMaxAngular n m k (response n j) (deriv (response n j)) (response m l) (deriv (response m l))
        (response k h) (deriv (response k h)) t:=by
    unfold mixedMaxAngular mixedPairSum
    rw [(response_deriv n J T).deriv,(response_deriv m L T).deriv]
  have D:mixedAltAngular n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
      (response k h) (responseSlope k h) t=
      mixedAltAngular n m k (response n j) (deriv (response n j)) (response m l) (deriv (response m l))
        (response k h) (deriv (response k h)) t:=by
    unfold mixedAltAngular mixedPairDifference
    rw [(response_deriv n J T).deriv,(response_deriv m L T).deriv]
  refine ⟨?_,?_,?_,?_⟩
  · unfold actualMixedMax mixedMaxSource;rw [A.deriv_eq,C]
  · unfold actualMixedMinus mixedMinusSource;rw [A.deriv_eq,C]
  · unfold actualMixedAltPlus mixedDifferencePlusSource;rw [B.deriv_eq,D]
  · unfold actualMixedAltMinus mixedDifferenceMinusSource;rw [B.deriv_eq,D]

def mixedBandInt (n m k : ℕ) (b : Fin 4) : ℤ :=
  if b=0 then (n:ℤ)+m+k else if b=1 then (n:ℤ)+m-k else if b=2 then (n:ℤ)-m+k else (n:ℤ)-m-k
def mixedBandFreq (n m k : ℕ) (b : Fin 4) : ℕ := (mixedBandInt n m k b).natAbs
def mixedBandSource (n m k : ℝ) (j l h : ℝ→ℝ) (b : Fin 4) :=
  if b=0 then actualMixedMax n m k j l h else if b=1 then actualMixedMinus n m k j l h
  else if b=2 then actualMixedAltPlus n m k j l h else actualMixedAltMinus n m k j l h

theorem signed_frequency_cosine (z : ℤ) (φ : ℝ):cos ((z.natAbs:ℝ)*φ)=cos ((z:ℝ)*φ) := by
  have E:(z.natAbs:ℝ)=|(z:ℝ)|:=by rw [Nat.cast_natAbs,Int.cast_abs]
  rw [E]
  by_cases H:0≤(z:ℝ)
  · rw [abs_of_nonneg H]
  · rw [abs_of_neg (lt_of_not_ge H),neg_mul,cos_neg]

theorem mixed_band_endpoint (n m k : ℕ) (N : 2≤n) (M : 2≤m) (K : 2≤k)
    {j l h : ℝ→ℝ} (J : InteriorSource j) (L : InteriorSource l) (H : InteriorSource h) (b : Fin 4):
    MixedOutputEndpoint (mixedBandFreq n m k b:ℝ) (mixedBandSource n m k j l h b) := by
  have N2:2≤(n:ℝ):=by exact_mod_cast N
  have M2:2≤(m:ℝ):=by exact_mod_cast M
  have K2:2≤(k:ℝ):=by exact_mod_cast K
  have N1:1<(n:ℝ):=by linarith only [N2]
  have M1:1<(m:ℝ):=by linarith only [M2]
  have K1:1<(k:ℝ):=by linarith only [K2]
  obtain ⟨A,B,C⟩:=actual_mixed_lower_endpoints N2 M2 K2 J L H
  fin_cases b
  · have D:=actual_mixed_max_endpoint N1 M1 K1 J L H
    simp [mixedBandFreq,mixedBandInt,mixedBandSource,abs_of_nonneg (show 0≤(n:ℝ)+m+k by positivity)]
    refine ⟨fun _=>D,?_,?_⟩ <;>intro E <;>exfalso <;>linarith only [N2,M2,K2,E]
  · simpa [mixedBandFreq,mixedBandInt,mixedBandSource,Nat.cast_natAbs,Int.cast_abs] using A
  · simpa [mixedBandFreq,mixedBandInt,mixedBandSource,Nat.cast_natAbs,Int.cast_abs] using B
  · simpa [mixedBandFreq,mixedBandInt,mixedBandSource,Nat.cast_natAbs,Int.cast_abs] using C

theorem mixed_band_sum (n m k : ℕ) (j l h : ℝ→ℝ) (t φ : ℝ):
    (∑b:Fin 4,mixedBandSource n m k j l h b t*cos ((mixedBandFreq n m k b:ℝ)*φ))=
      actualMixedMax n m k j l h t*cos (((n:ℝ)+m+k)*φ)+
      actualMixedMinus n m k j l h t*cos (((n:ℝ)+m-k)*φ)+
      actualMixedAltPlus n m k j l h t*cos (((n:ℝ)-m+k)*φ)+
      actualMixedAltMinus n m k j l h t*cos (((n:ℝ)-m-k)*φ) := by
  simp_rw [mixedBandFreq,signed_frequency_cosine]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  norm_num [mixedBandInt,mixedBandSource]
  ring

variable {ι : Type*}

abbrev MixedIndex (ι : Type*) := ι×ι×ι×Fin 4
def mixedIndices (s : Finset ι) : Finset (MixedIndex ι) :=
  s.product (s.product (s.product Finset.univ))
def mixedIndexFreq (n : ι→ℕ) (a : MixedIndex ι) :=
  mixedBandFreq (n a.2.1) (n a.2.2.1) (n a.1) a.2.2.2
def mixedIndexSource (n : ι→ℕ) (j : ι→ℝ→ℝ) (a : MixedIndex ι) :=
  mixedBandSource (n a.2.1) (n a.2.2.1) (n a.1)
    (j a.2.1) (j a.2.2.1) (j a.1) a.2.2.2

def actualFiniteLeading (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ) :=
  finiteGraph s (fun i=>(n i:ℝ)) (fun i=>response (n i) (j i))

theorem actual_finite_leading_jets (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,2≤n i) (J : ∀i∈s,InteriorSource (j i)):
    InteriorGraphJets (actualFiniteLeading s n j) := by
  apply finite_graph_jets
  intro i I
  have P:1<n i:=by have E:=N i I;omega
  exact response_radial_C2 (by exact_mod_cast P) (J i I)

theorem actual_finite_mixed_source_decomposition (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,2≤n i) (J : ∀i∈s,InteriorSource (j i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    cubicGraphEuler (actualFiniteLeading s n j) t φ=
      ∑a∈mixedIndices s,mixedIndexSource n j a t*cos ((mixedIndexFreq n a:ℝ)*φ) := by
  have U:∀i∈s,radialC2 (response (n i) (j i)):=by
    intro i I
    have P:1<n i:=by have E:=N i I;omega
    exact response_radial_C2 (by exact_mod_cast P) (J i I)
  unfold actualFiniteLeading
  rw [actual_finite_cubic_euler_sources s (fun i=>(n i:ℝ)) (fun i=>response (n i) (j i)) U T φ]
  unfold finiteTripleEulerSources mixedIndices mixedIndexSource mixedIndexFreq
  simp only [Finset.product_eq_sprod,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k K;apply Finset.sum_congr rfl
  intro i I;apply Finset.sum_congr rfl
  intro m M
  rw [mixed_band_sum (n i) (n m) (n k) (j i) (j m) (j k)]
  obtain ⟨A,B,C,D⟩:=actual_mixed_sources_actual_derivative (n i) (n m) (n k) (J i I) (J m M) (J k K) T
  rw [A,B,C,D]

theorem actual_finite_generated_QES_residual (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,2≤n i) (J : ∀i∈s,InteriorSource (j i)):
    ∃g:ℝ→ℝ→ℝ,InteriorGraphJets g ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE g t φ+cubicGraphEuler (actualFiniteLeading s n j) t φ=0) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph (actualFiniteLeading s n j) g eps) t φ-
          eps*jacobiPDE (actualFiniteLeading s n j) t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0)) := by
  apply finite_corrected_QES_of_sources (mixedIndices s) (mixedIndexFreq n) (mixedIndexSource n j)
  · intro a A
    rcases a with ⟨k,i,m,b⟩
    have E:k∈s ∧ i∈s ∧ m∈s ∧ b∈(Finset.univ:Finset (Fin 4)):=by
      simpa only [mixedIndices,Finset.product_eq_sprod,Finset.mem_product] using A
    exact mixed_band_endpoint (n i) (n m) (n k) (N i E.2.1) (N m E.2.2.1) (N k E.1)
      (J i E.2.1) (J m E.2.2.1) (J k E.1) b
  · exact actual_finite_leading_jets s n j N J
  · intro t T φ;exact actual_finite_mixed_source_decomposition s n j N J T φ

#print axioms mixed_band_endpoint
#print axioms mixed_band_sum
#print axioms actual_finite_generated_QES_residual
end AdS4CFT3.DiskQES.Angular
