import AdS4CFT3.DiskQESAngularPositiveMixedEndpoint
import AdS4CFT3.DiskQESAngularActualMixedBandAssembly

/-!
# All actual output bands for incoming positive integer harmonics

Incoming exceptional dipoles do not spoil the full finite mixture
source inversion. For an ordered triple of positive integer
harmonics, a lower signed band either has frequency gap at least
four, or the precise gap-two resonance with one opposing dipole.
At the latter, the actual source factor has its extra axial zero.
The radial zero output has total frequency at least four.
Consequently every actual band receives the correct endpoint
kernel contract also when one or more incoming modes are dipoles.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular

def positiveBandSource (n m k : ℕ) (u v z : ℝ→ℝ) (b : Fin 4) :=
  if b=0 then positiveMaxSource n m k u v z else if b=1 then positiveMinusSource n m k u v z
  else if b=2 then positiveAltPlusSource n m k u v z else positiveAltMinusSource n m k u v z

theorem positive_minus_output_gap (n m k : ℕ) (N:0<n) (M:0<m) (K:0<k):
    |(n:ℝ)+m-k|+4≤(n:ℝ)+m+k ∨ ((n:ℝ)+m+k=|(n:ℝ)+m-k|+2) := by
  by_cases E:k=1
  · right;subst k
    rw [Nat.cast_one,abs_of_nonneg (show 0≤(n:ℝ)+m-1 by
      have X:1≤(n:ℝ):=by exact_mod_cast N
      have Y:1≤(m:ℝ):=by exact_mod_cast M
      linarith only [X,Y])]
    ring
  · left
    have P:2≤k:=by omega
    exact_mod_cast (mixed_sum_minus_gap_positive n m k N M K).2 P

theorem positive_alt_plus_output_gap (n m k : ℕ) (N:0<n) (M:0<m) (K:0<k):
    |(n:ℝ)-m+k|+4≤(n:ℝ)+m+k ∨ ((n:ℝ)+m+k=|(n:ℝ)-m+k|+2 ∧ m=1) := by
  by_cases E:m=1
  · right;refine ⟨?_,E⟩;subst m
    rw [Nat.cast_one,abs_of_nonneg (show 0≤(n:ℝ)-1+k by
      have X:1≤(n:ℝ):=by exact_mod_cast N
      have Y:1≤(k:ℝ):=by exact_mod_cast K
      linarith only [X,Y])]
    ring
  · left;have P:2≤m:=by omega
    exact_mod_cast (mixed_alt_plus_gap_positive n m k N M K).2 P

theorem positive_alt_minus_output_gap (n m k : ℕ) (N:0<n) (M:0<m) (K:0<k):
    |(n:ℝ)-m-k|+4≤(n:ℝ)+m+k ∨ ((n:ℝ)+m+k=|(n:ℝ)-m-k|+2 ∧ n=1) := by
  by_cases E:n=1
  · right;refine ⟨?_,E⟩;subst n
    rw [Nat.cast_one,abs_of_nonpos (show (1:ℝ)-m-k≤0 by
      have X:1≤(m:ℝ):=by exact_mod_cast M
      have Y:1≤(k:ℝ):=by exact_mod_cast K
      linarith only [X,Y])]
    ring
  · left;have P:2≤n:=by omega
    exact_mod_cast (mixed_alt_minus_gap_positive n m k N M K).2 P

theorem positive_lower_zero_total (n m k : ℕ) (N:0<n) (M:0<m) (K:0<k):
    (|(n:ℝ)+m-k|=0→4≤(n:ℝ)+m+k) ∧
      (|(n:ℝ)-m+k|=0→4≤(n:ℝ)+m+k) ∧
      (|(n:ℝ)-m-k|=0→4≤(n:ℝ)+m+k) := by
  have H:3≤n+m+k:=by omega
  by_cases E:4≤n+m+k
  · have P:(4:ℝ)≤(n:ℝ)+m+k:=by exact_mod_cast E
    exact ⟨fun _=>P,fun _=>P,fun _=>P⟩
  · have A:n=1:=by omega
    have B:m=1:=by omega
    have C:k=1:=by omega
    simp [A,B,C]

theorem all_positive_mixed_lower_endpoints {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : PositiveLeadingMode n j u) (L : PositiveLeadingMode m l v) (H : PositiveLeadingMode k h z):
    MixedOutputEndpoint |(n:ℝ)+m-k| (positiveMinusSource n m k u v z) ∧
      MixedOutputEndpoint |(n:ℝ)-m+k| (positiveAltPlusSource n m k u v z) ∧
      MixedOutputEndpoint |(n:ℝ)-m-k| (positiveAltMinusSource n m k u v z) := by
  obtain ⟨A,B,C⟩:=positive_mixed_lower_profiles J L H
  obtain ⟨_,C1,C2,C3⟩:=positive_mixed_all_continuous J L H
  obtain ⟨_,R1,R2,R3⟩:=positive_mixed_all_rim_zero J L H
  obtain ⟨Z1,Z2,Z3⟩:=positive_lower_zero_total n m k J.positive L.positive H.positive
  have G1:=positive_minus_output_gap n m k J.positive L.positive H.positive
  have G2:=positive_alt_plus_output_gap n m k J.positive L.positive H.positive
  have G3:=positive_alt_minus_output_gap n m k J.positive L.positive H.positive
  exact ⟨positive_lower_endpoint_dispatch A C1 R1 (G1.imp id fun H=>⟨H,True.intro⟩) Z1,
    positive_lower_endpoint_dispatch B C2 R2 G2 Z2,positive_lower_endpoint_dispatch C C3 R3 G3 Z3⟩

theorem positive_band_endpoint {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : PositiveLeadingMode n j u) (L : PositiveLeadingMode m l v) (H : PositiveLeadingMode k h z) (b : Fin 4):
    MixedOutputEndpoint (mixedBandFreq n m k b:ℝ) (positiveBandSource n m k u v z b) := by
  have N:=J.positive
  have M:=L.positive
  have K:=H.positive
  have P:1<n+m+k:=by omega
  have Q:1<(n:ℝ)+m+k:=by exact_mod_cast P
  obtain ⟨A,B,C⟩:=all_positive_mixed_lower_endpoints J L H
  fin_cases b
  · have D:=positive_max_endpoint J L H
    simp [mixedBandFreq,mixedBandInt,positiveBandSource,abs_of_nonneg (show 0≤(n:ℝ)+m+k by positivity)]
    exact ⟨fun _=>D,fun E=>by linarith only [Q,E],fun E=>by linarith only [Q,E]⟩
  · simpa [mixedBandFreq,mixedBandInt,positiveBandSource,Nat.cast_natAbs,Int.cast_abs] using A
  · simpa [mixedBandFreq,mixedBandInt,positiveBandSource,Nat.cast_natAbs,Int.cast_abs] using B
  · simpa [mixedBandFreq,mixedBandInt,positiveBandSource,Nat.cast_natAbs,Int.cast_abs] using C

#print axioms all_positive_mixed_lower_endpoints
#print axioms positive_band_endpoint
end AdS4CFT3.DiskQES.Angular
