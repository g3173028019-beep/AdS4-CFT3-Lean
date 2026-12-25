import AdS4CFT3.D4FluxPrimitiveColorEmbedding
import AdS4CFT3.D4FluxCompleteIndexWeightOne

/-! # Level-one single-brane index distinguishes the two-particle threshold

At rank one there is no flux (1,1) on two separate colors and
no pair of different colors with charges (1,−1). At physical
weight one only Q=0 and Q=±2 survive. The complete localization
coefficient is therefore one mesonic quartet plus a triplet in
each charged sector: ten unrefined versus twenty for N≥2. This
is a finite-rank Gauss/Weyl constraint, not the deletion of a
particle postulated to be absent from bulk supergravity. -/
noncomputable section
namespace AdS4CFT3.D4FluxLevelOneWeightOneSingleBrane
open D4FluxNonabelianOrdinaryIndexShell (Flux)
open D4FluxNonabelianMagneticWindow (size)
open D4FluxNonabelianHolonomyShell (projected)
open D4FluxCompleteIndexFiniteSum (full summand Sector)
open D4FluxIndexPerturbativeWindow (diagonal matched_cost high_cost)
open D4FluxPrimitiveColorEmbedding (positive negative)
open D4FluxRankTwoGroundCharacter (chi)
def flux (i:Fin 3):Flux 1:=fun _=>![(0:ℤ),2,-2] i
def orbit (i:Fin 3):Sector 1:=(flux i,flux i)
theorem supported (r s:ℂ) (z:Sector 1) (H:summand 2 1 r s z≠0):z∈Finset.univ.image orbit := by
  have e:z.1=z.2:=by by_contra ne;exact H (high_cost 2 1 _ _ _ (by decide) ne)
  obtain ⟨m,t⟩:=z;change m=t at e;subst t;unfold summand at H;split at H
  · have L:|m 0|≤2:=by simpa [size,Fin.sum_univ_one] using matched_cost 2 1 m r s H
    have P:(2:ℤ)∣2-m 0:=by
      by_contra N;apply H;rw [diagonal];apply D4FluxArbitraryGNOSectorParity.vanishes;simpa [Fin.sum_univ_one] using N
    obtain ⟨p,h⟩:=P
    have S:m 0=0 ∨ m 0=2 ∨ m 0= -2:=by rcases le_or_gt 0 (m 0) with H|H <;>simp_all [abs_of_nonneg,abs_of_neg] <;>omega
    have R {i:Fin 3} (Q:m 0=flux i 0):(m,m)∈Finset.univ.image orbit:=by
      refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
      have U:flux i=m:=by funext j;fin_cases j;exact Q.symm
      simp [orbit,U]
    rcases S with u|u|u
    · exact R (i:=0) u
    · exact R (i:=1) u
    · exact R (i:=2) u
  · contradiction
theorem injective:Function.Injective orbit:=by
  intro i j h;have e:=congrArg (fun z:Sector 1=>z.1 0) h;fin_cases i <;>fin_cases j <;>first |rfl |(norm_num [orbit,flux] at e)
theorem full_trace (r s:ℂ):full 1 1 2 r s=∑i:Fin 3,projected 2 1 (flux i) (flux i) r s := by
  have e:full 1 1 2 r s=∑z∈Finset.univ.image orbit,summand 2 1 r s z:=tsum_eq_sum (fun z N=>by by_contra ne;exact N (supported r s z ne))
  rw [e,Finset.sum_image injective.injOn];apply Finset.sum_congr rfl;intro i _
  have M:Antitone (flux i):=antitone_const;simp [summand,orbit,M,diagonal]
theorem index (r s:ℂ):full 1 1 2 r s=(r+r⁻¹)*(s+s⁻¹)+chi 2 r+chi 2 s := by
  have Z:flux 0=0:=rfl
  have P:flux 1=Pi.single (0:Fin 1) 2:=by funext i;fin_cases i <;>simp [flux]
  have N:flux 2=Pi.single (0:Fin 1) (-2):=by funext i;fin_cases i <;>simp [flux]
  have A:projected 2 1 (flux 1) (flux 1) r s=chi 2 r:=by rw [P];exact positive (0:Fin 1) 1 2 (by decide) _ _
  have B:projected 2 1 (flux 2) (flux 2) r s=chi 2 s:=by rw [N];exact negative (0:Fin 1) 1 2 (by decide) _ _
  rw [full_trace,Fin.sum_univ_three,Z,D4FluxCompleteIndexWeightOne.middle,A,B]
theorem unrefined:full 1 1 2 1 1=10:=by rw [index,D4FluxRankTwoGroundCharacter.dimension];norm_num
end AdS4CFT3.D4FluxLevelOneWeightOneSingleBrane
#print axioms AdS4CFT3.D4FluxLevelOneWeightOneSingleBrane.unrefined
