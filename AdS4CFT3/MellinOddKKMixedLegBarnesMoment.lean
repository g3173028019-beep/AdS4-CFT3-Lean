import AdS4CFT3.MellinOddKKSingleSumPrimaryNode
/-!
# Barnes moments with marked insertions on opposite Mellin legs

Physical quadrature is a finite linear functional on the actual
integer Newton values. Once its rising-basis normalization is
supplied, its mixed moments are forced by
(A−t+q)(t)_j=(A+q+j)(t)_j−(t)_{j+1}. The explicit mixed first
Barnes lemma is consequently available without an extra contour
or orthogonality assumption.
-/
namespace AdS4CFT3.MellinOddKKMixedLegBarnesMoment
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (newton₀ moment₀)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
noncomputable section

def coord (j:ℕ):(ℕ→ℚ)→ₗ[ℚ]ℚ where
  toFun f:=newton₀ f j
  map_add' f g:=by
    unfold newton₀;simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]
  map_smul' a f:=by
    unfold newton₀;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [←mul_div_assoc,Finset.mul_sum]
    congr 1;apply sum_congr rfl;intro i hi;ring

def measure (A:ℚ) (n J:ℕ):(ℕ→ℚ)→ₗ[ℚ]ℚ:= ∑k∈range (J+1),moment₀ A n k • coord k

theorem ordinary (A:ℚ) (n J:ℕ) (f:ℕ→ℚ):
    measure A n J f=∑k∈range (J+1),newton₀ f k*moment₀ A n k:=by
  unfold measure;simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply sum_congr rfl;intro i hi;change moment₀ A n i*newton₀ f i=newton₀ f i*moment₀ A n i;ring

def wave (A:ℚ) (q j:ℕ):ℕ→ℚ:=fun m=>poch (A+m) q*poch (-(m:ℚ)) j
def mixed (A:ℚ) (n q j:ℕ):ℚ:=
  poch A (n+j)*poch A (q+j)*poch A n*poch A q/(poch (2*A) (n+q+j)*n.factorial)

theorem shift (A:ℚ) (q j:ℕ):wave A (q+1) j=(A+q+j) • wave A q j-wave A q (j+1):=by
  funext m;change poch (A+m) (q+1)*poch (-(m:ℚ)) j=
    (A+q+j)*(poch (A+m) q*poch (-(m:ℚ)) j)-poch (A+m) q*poch (-(m:ℚ)) (j+1)
  rw [poch,poch];ring

theorem contiguous {A:ℚ} (hA:0<A) (n q j:ℕ):
    mixed A n (q+1) j=(A+q+j)*mixed A n q j-mixed A n q (j+1):=by
  let X:=poch A (n+j);let Y:=poch A (q+j);let U:=poch A n;let W:=poch A q
  let Z:=poch (2*A) (n+q+j);let F:ℚ:=n.factorial
  have nz:Z≠0:=(positive (by positivity) _).ne'
  have nf:F≠0:=by unfold F;positivity
  have h:0<2*A+(n:ℚ)+q+j:=by positivity
  unfold mixed
  rw [show q+1+j=(q+j)+1 by omega,show n+(q+1)+j=(n+q+j)+1 by omega]
  change X*((A+((q+j:ℕ):ℚ))*Y)*U*((A+q)*W)/
      (((2*A+((n+q+j:ℕ):ℚ))*Z)*F)=(A+q+j)*(X*Y*U*W/(Z*F))-
      ((A+((n+j:ℕ):ℚ))*X)*((A+((q+j:ℕ):ℚ))*Y)*U*W/
        (((2*A+((n+q+j:ℕ):ℚ))*Z)*F)
  simp only [Nat.cast_add]
  rw [show 2*A+((n:ℚ)+q+j)=2*A+n+q+j by ring]
  field_simp [nz,nf,h.ne'] <;> ring

def RisingBasis (J:ℕ):Prop:=∀ j, j≤J → ∀k,k≤J→
  newton₀ (fun m=>poch (-(m:ℚ)) j) k=if k=j then 1 else 0

theorem first {A:ℚ} (hA:0<A) {J:ℕ} (base:RisingBasis J) (n q j:ℕ) (degree:q+j≤J):
    measure A n J (wave A q j)=mixed A n q j:=by
  induction q generalizing j with
  | zero=>
    have P:wave A 0 j=(fun m:ℕ=>poch (-(m:ℚ)) j):=by funext m;simp [wave,poch]
    rw [P,ordinary]
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · rw [base j (by omega) j (by omega),if_pos rfl,one_mul]
      unfold moment₀ mixed;simp only [Nat.zero_add,Nat.add_zero,poch,mul_one];ring
    · intro k hk ne
      rw [base j (by omega) k (by have:=mem_range.mp hk;omega),if_neg ne,zero_mul]
  | succ q ih=>
    rw [show q+1=q.succ from rfl,shift,map_sub,map_smul,smul_eq_mul,
      ih j (by omega),ih (j+1) (by omega),contiguous hA]

theorem rising_pair {A:ℚ} (hA:0<A) (n J j:ℕ) (hj:j≤J):
    mixed A n (J-j) j/(poch A (J-j)*poch A j)=
      (poch A n*poch A J/(poch (2*A) (n+J)*n.factorial))*poch (A+j) n:=by
  have U:poch A (J-j)≠0:=(positive hA _).ne'
  have V:poch A j≠0:=(positive hA _).ne'
  unfold mixed
  rw [show J-j+j=J by omega,show n+(J-j)+j=n+J by omega,Nat.add_comm n j,append A j n]
  field_simp [U,V] <;> ring

#print axioms first
#print axioms rising_pair
end
end AdS4CFT3.MellinOddKKMixedLegBarnesMoment
