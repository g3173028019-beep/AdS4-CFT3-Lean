import AdS4CFT3.D4FluxUnitChargeGroundHaar
import AdS4CFT3.D4FluxIndexChargeConjugation
import AdS4CFT3.D4FluxTopologicalIndexCoefficient

/-! # First complete nonperturbative coefficient of the ordinary ABJM index

At absolute twice-index degree k the two primitive magnetic
backgrounds contribute χₖ(r), χₖ(s), respectively. The only other
possible contribution is explicitly the zero-GNO determinant. At
odd k its parity forbids it; in particular for level one the actual
all-rank index begins 1+(r+r⁻¹+s+s⁻¹)x^{1/2}+... after finite-rank
Gauss projection. This formula does not discard potential fermion
cancellations at *higher* degrees or in even-grade zero-flux terms. -/
noncomputable section
namespace AdS4CFT3.D4FluxFirstMonopoleIndexCharacter
open D4FluxFirstMagneticIndexWindow (up down first different positive_ordered negative_ordered three_sectors admitted up_charge down_charge)
open D4FluxNonabelianHolonomyShell (projected)
open D4FluxNonabelianOrdinaryIndexShell (Flux)
open D4FluxCompleteIndexFiniteSum (full atDegree exactBox summand Sector bounded)
open D4FluxTopologicalIndexCoefficient (refined charge)
open D4FluxIndexPerturbativeWindow (diagonal)
open D4FluxRankTwoGroundCharacter (chi)
theorem reverse (n:ℕ):(-up n) ∘ Equiv.swap 0 (Fin.last n)=down n := by
  funext i;by_cases h:i=Fin.last n
  · subst i;simp [up,down,Pi.single_apply]
  · have z:Equiv.swap 0 (Fin.last n) i≠0:=by
      intro eq;apply h;have e:=congrArg (Equiv.swap 0 (Fin.last n)) eq;simpa using e
    simp [up,down,Pi.single_apply,z,h]
theorem conjugate (n k:ℕ) (r s:ℂ):projected k k (down n) (down n) r s=chi k s := by
  calc
    _=projected k k (-up n) (-up n) r s:=by
      simpa only [reverse] using D4FluxIndexWeylChamberIntegral.coefficients k k (Equiv.swap 0 (Fin.last n)) (Equiv.swap 0 (Fin.last n)) (-up n) (-up n) r s
    _=projected k k (up n) (up n) s r:=D4FluxIndexChargeConjugation.fixed k k (up n) (up n) s r
    _=_:=D4FluxUnitChargeGroundHaar.ground n k s r
theorem onset (n k:ℕ) [NeZero k] (r s:ℂ):
    full (n+1) k k r s=projected k k (0:Flux (n+1)) 0 r s+chi k r+chi k s := by
  have K:=NeZero.pos k
  rw [three_sectors n k k (by omega) (by omega),D4FluxUnitChargeGroundHaar.ground,conjugate]
theorem neutral_odd (n k D:ℕ) (O:Odd D) (r s:ℂ):projected D k (0:Flux n) 0 r s=0 := by
  apply D4FluxArbitraryGNOSectorParity.vanishes;intro div
  obtain ⟨a,h⟩:=O;obtain ⟨b,l⟩:=div
  simp only [Pi.zero_apply,Finset.sum_const_zero,mul_zero,sub_zero] at l;omega
theorem perturbative_odd (n k D:ℕ) [NeZero k] (L:D<k) (O:Odd D) (r s:ℂ):
    full n k D r s=0 := by rw [D4FluxIndexPerturbativeWindow.perturbative n k D L,neutral_odd n 0 D O]
theorem odd_level (n k:ℕ) [NeZero k] (O:Odd k) (r s:ℂ):
    full (n+1) k k r s=chi k r+chi k s := by rw [onset,neutral_odd _ _ _ O,zero_add]
theorem level_one (n:ℕ) (r s:ℂ):full (n+1) 1 1 r s=r+r⁻¹+(s+s⁻¹) := by
  rw [odd_level _ _ (by decide),D4FluxRankTwoGroundCharacter.one,D4FluxRankTwoGroundCharacter.one]
theorem two_topological_sectors (n k:ℕ) [NeZero k] (r s:ℂ) (Q:ℤ):
    refined (n+1) k k r s Q=
      (if Q=0 then projected k k (0:Flux (n+1)) 0 r s else 0)+
      (if Q=1 then chi k r else 0)+(if Q= -1 then chi k s else 0) := by
  classical
  let f:=fun z:Sector (n+1)=>if charge z.1=Q then summand k k r s z else 0
  have f_nonzero (z:Sector (n+1)) (H:f z≠0):summand k k r s z≠0:=by unfold f at H;split at H <;>simp_all
  have H (z:Sector (n+1)) (ne:summand k k r s z≠0):z∈exactBox (n+1) k k:=
    Finset.mem_product.mpr (bounded k k z.1 z.2 r s (D4FluxTopologicalIndexCoefficient.actual k k r s z ne))
  have b (z:Sector (n+1)) (N:z∉exactBox (n+1) k k):f z=0:=by by_contra n;exact N (H _ (f_nonzero _ n))
  have p:=NeZero.pos k
  have e (z:Sector (n+1)) (N:z∉first n):f z=0:=by by_contra ne;exact N (admitted k k (by omega) (by omega) r s z (f_nonzero _ ne))
  have b':∑'z:Sector (n+1),f z=∑z∈exactBox (n+1) k k,f z:=tsum_eq_sum b
  have e':∑'z:Sector (n+1),f z=∑z∈first n,f z:=tsum_eq_sum e
  rw [D4FluxTopologicalIndexCoefficient.coefficient]
  change ∑z∈exactBox (n+1) k k,f z=_
  rw [←b',e'];have H:=different n;have Z:Antitone (0:Flux (n+1)):=antitone_const
  simp [f,first,summand,H.1,H.2.1,H.2.2,Ne.symm H.1,Ne.symm H.2.1,Ne.symm H.2.2,Z,positive_ordered,negative_ordered,
    charge,up_charge,down_charge,diagonal,D4FluxUnitChargeGroundHaar.ground,conjugate,eq_comm,add_assoc]
end AdS4CFT3.D4FluxFirstMonopoleIndexCharacter
#print axioms AdS4CFT3.D4FluxFirstMonopoleIndexCharacter.level_one
#print axioms AdS4CFT3.D4FluxFirstMonopoleIndexCharacter.two_topological_sectors
