import AdS4CFT3.D4FluxActualSixFermionHaarLensRegression
import AdS4CFT3.D4FluxActualFermionGroundLensArithmetic
import AdS4CFT3.D4FluxActualFermionAlternateLiftGround

/-! # True physical massless fermion count for all lens levels

At N=0 the actual six-field Haar count has only the light
gravitino and light trace, with the true ordinary monogenic
rank in degrees zero (even input Weyl) and one (odd input).
Their actual harmonic scalar/Fock allowed sets have weights
bounded by two. Thus every untwisted k>2 selects exactly the
same true sectors as k=3; the admissible alternate character
on k=2j is absent at ground for j≥3. This upgrades earlier
shell arithmetic into real physical Haar-state counts at
every lens level, with the exceptional k=4 alternate lift.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSixFermionGroundAllLens
open D4FluxActualSixFermionHaarLensCount (physicalLensFermion exact_six_physical_lens_count exactMultiplicity)
open D4FluxActualMonogenicDeckFischerRank (monogenicMultiplicity harmonicMultiplicity)
open D4FluxActualScalarExplicitResidues (allowed charge)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxActualFermionGroundLensArithmetic (bottom_even_charge first_odd_charge large_div)
open D4FluxActualFermionAlternateLiftGround (no_large_alt_charge)
open D4FluxActualFermionLevelArithmetic (polarRS)
open D4FluxEightCliffordChiralRealization (Ket)
set_option maxHeartbeats 100000

theorem actual_allowed_large {b:Bool} {n k:ℕ} (hk:2<k)
    (H:∀s:Ket,∀a:Fin (n+1),|(a.val:ℤ)-((n-a.val:ℕ):ℤ)+fockWeight b s|≤2)
    (s:Ket):allowed n k (0-fockWeight b s)=allowed n 3 (0-fockWeight b s):=by
  unfold allowed
  apply Finset.filter_congr
  intro a ha
  have A:a<n+1:=Finset.mem_range.mp ha
  have Q:=H s ⟨a,A⟩
  have E:charge n a-(0-fockWeight b s)=(a:ℤ)-((n-a:ℕ):ℤ)+fockWeight b s:=by
    unfold charge
    ring
  rw [E]
  exact (large_div hk Q).trans (large_div (by decide:2<3) Q).symm

theorem harmonic_large {b:Bool} {n k:ℕ} (hk:2<k)
    (H:∀s:Ket,∀a:Fin (n+1),|(a.val:ℤ)-((n-a.val:ℕ):ℤ)+fockWeight b s|≤2):
    harmonicMultiplicity b n k 0=harmonicMultiplicity b n 3 0:=by
  unfold harmonicMultiplicity
  apply Finset.sum_congr rfl
  intro s _
  rw [actual_allowed_large hk H s]

theorem physical_massless_standard {k:ℕ} (hk:2<k):
    physicalLensFermion false 0 k (by omega) 0=64:=by
  have A:=harmonic_large hk bottom_even_charge
  have B:=harmonic_large hk first_odd_charge
  have E:harmonicMultiplicity false 0 3 0=6:=by decide
  have F:harmonicMultiplicity true 1 3 0=32:=by decide
  rw [E] at A
  rw [F] at B
  rw [exact_six_physical_lens_count]
  norm_num [exactMultiplicity,polarRS,monogenicMultiplicity,A,B]

theorem actual_allowed_alt_empty {b:Bool} {n j:ℕ} (hj:3≤j)
    (H:∀s:Ket,∀a:Fin (n+1),|(a.val:ℤ)-((n-a.val:ℕ):ℤ)+fockWeight b s|≤2)
    (s:Ket):allowed n (2*j) ((j:ℤ)-fockWeight b s)=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨A,B⟩:=Finset.mem_filter.mp ha
  have Q:=H s ⟨a,Finset.mem_range.mp A⟩
  have E:charge n a-((j:ℤ)-fockWeight b s)=
      (a:ℤ)-((n-a:ℕ):ℤ)+fockWeight b s-(j:ℤ):=by
    unfold charge
    ring
  rw [E] at B
  exact no_large_alt_charge hj Q B

theorem harmonic_alt_empty {b:Bool} {n j:ℕ} (hj:3≤j)
    (H:∀s:Ket,∀a:Fin (n+1),|(a.val:ℤ)-((n-a.val:ℕ):ℤ)+fockWeight b s|≤2):
    harmonicMultiplicity b n (2*j) j=0:=by
  unfold harmonicMultiplicity
  simp_rw [actual_allowed_alt_empty hj H]
  simp

theorem physical_massless_alternate_large {j:ℕ} (hj:3≤j):
    physicalLensFermion false 0 (2*j) (by omega) (j:ℤ)=0:=by
  have A:=harmonic_alt_empty hj bottom_even_charge
  have B:=harmonic_alt_empty hj first_odd_charge
  rw [exact_six_physical_lens_count]
  norm_num [exactMultiplicity,polarRS,monogenicMultiplicity,A,B]

end AdS4CFT3.D4FluxActualSixFermionGroundAllLens
#print axioms AdS4CFT3.D4FluxActualSixFermionGroundAllLens.physical_massless_standard
#print axioms AdS4CFT3.D4FluxActualSixFermionGroundAllLens.physical_massless_alternate_large
