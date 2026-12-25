import AdS4CFT3.MellinOddKKSecondRadialMiddleWave
import AdS4CFT3.MellinOddKKDepthNormalizedPivot
/-!
# Actual second-depth transfer to J−2

The first off-diagonal even wave is a difference of two original
normalized Taylor observations. This follows from the unit-diagonal
pivot of the physical Mack descendant, not from an imposed spectrum.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialActualMiddle
open Finset
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKDepthNormalizedPivot (computed normalized)
open MellinOddKKEvenBandPivot (pivot)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDepthNormalizedColumn (observation)
open MellinOddKKSecondRadialMiddleWaveForms (stepTwo middle)
open MellinOddKKRationalDescendantCollinearExpansion (base)
noncomputable section

theorem firstPivot (A:ℚ) (s:ℕ) (f:ℕ→ℚ):
    pivot A s f 1=f (s+2)-f s*kernel A s (s+2):=by
  rw [pivot,Fin.sum_univ_one]
  norm_num only [Fin.val_zero,Nat.mul_zero,Nat.add_zero, Nat.mul_one]
  rw [pivot]
  simp

theorem kstep {A:ℚ} (hA:1/2<A) {J:ℕ} (hJ:4≤J):
    kernel (A+2) (J-4) (J-4+2)=stepTwo A J:=by
  have H:(4:ℚ)≤J:=by exact_mod_cast hJ
  rw [kernel,ite_eq_left (by omega),show J-4+2-(J-4)=2 by omega,Nat.cast_sub hJ]
  norm_num only [Nat.cast_ofNat]
  rw [show A+2+((J:ℚ)-4)=A+J-2 by ring]
  unfold stepTwo
  norm_num [poch]
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem actual (p i j:ℕ) (hp:1<(p:ℚ)) (hj:2≤j):
    transfer p i (2*j) 2 (2*(j-1))=head₀ p i (2*j)*middle (a₀ p+i) (2*j:ℕ):=by
  rw [←MellinOddKKDepthNormalizedPivot.exact p i j 2 (j-1) hp]
  unfold computed
  rw [ite_eq_left (show j-2≤j-1 ∧ j-1≤j by omega),
    show j-1-(j-2)=1 by omega,firstPivot]
  let A:=a₀ (p:ℚ)+i
  let J:=2*j
  let s:=J-4
  have A0:1/2<A:=by unfold A a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]
  have J0:4≤J:=by unfold J;omega
  have S:2*(j-2)=s:=by unfold s J;omega
  have B:base (p:ℚ) i 2=A+2:=by unfold base A a₀;ring
  rw [S,B]
  unfold normalized
  change head₀ p i J*((if s≤s+2 then kernel (A+2) s (s+2)*observation A J 2 (s+2-s) else 0)-
      (if s≤s then kernel (A+2) s s*observation A J 2 (s-s) else 0)*kernel (A+2) s (s+2))=_
  rw [ite_eq_left (by omega),ite_eq_left (by omega),show s+2-s=2 by omega,Nat.sub_self]
  have K:kernel (A+2) s s=1:=by simp [kernel,poch]
  rw [K,one_mul,kstep A0 J0]
  calc
    _=head₀ p i J*(stepTwo A J*(observation A J 2 2-observation A J 2 0)):=by ring
    _=_:=by rw [MellinOddKKSecondRadialMiddleWave.actual A0 j hj]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSecondRadialActualMiddle
