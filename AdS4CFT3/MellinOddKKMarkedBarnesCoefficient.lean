import AdS4CFT3.MellinOddKKFourLegBarnesProduct
import AdS4CFT3.MellinOddKKDescendantColumnReadout
/-!
# One exact Barnes coefficient behind the marked radial descendant

The old marked-column readout has two independent binomial
indices k and l. Integrate its two beta factors first. All
M−j−l dependence cancels against the same-side denominator;
the l dependence is now just a single rising polynomial
(A+l)_n. This cancellation is essential for the finite physical
spin band at every radial depth.
-/
namespace AdS4CFT3.MellinOddKKMarkedBarnesCoefficient
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKMixedLegBarnesMoment (RisingBasis measure)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKFourLegBarnesProduct (legs barnes three)
noncomputable section

def pair (A:ℚ) (M j k l:ℕ):ℕ→ℚ:=fun m=>
  B (A+m) (-(m:ℚ)) (M-j-l) (j-k)*B (A+m) (-(m:ℚ)) 0 l

def common (A:ℚ) (M j k n:ℕ):ℚ:=
  poch A (M-j)*poch A (n+(j-k))/(poch (2*A) (M-k+n)*n.factorial)

theorem two_legs (A:ℚ) (M j k l:ℕ) (hj:j≤M) (hk:k≤j) (hl:l≤M-j):
    pair A M j k l=(1/(poch A (M-k-l)*poch A l)) • legs A (M-j-l) (j-k) l 0:=by
  funext m;change _=(1/(poch A (M-k-l)*poch A l))*_
  unfold pair B legs;simp only [show A+m+ -(m:ℚ)=A by ring,poch,Nat.zero_add,mul_one,one_mul]
  rw [show M-j-l+(j-k)=M-k-l by omega];ring

theorem cancel {A:ℚ} (hA:0<A) (M j k l n:ℕ) (hj:j≤M) (hk:k≤j) (hl:l≤M-j):
    (1/(poch A (M-k-l)*poch A l))*(barnes A (M-j-l) (j-k) l n/n.factorial)=
      common A M j k n*poch (A+l) n:=by
  have D:poch A (M-k-l)≠0:=(positive hA _).ne'
  have E:poch A l≠0:=(positive hA _).ne'
  unfold barnes common
  rw [show M-j-l+(j-k)=M-k-l by omega,show M-j-l+l=M-j by omega,
    show M-k-l+l+n=M-k+n by omega,Nat.add_comm n l,append A l n]
  field_simp [D,E] <;> ring

theorem observed {A:ℚ} (hA:0<A) {J:ℕ} (basis:RisingBasis J) (M j k l n:ℕ)
    (hM:M≤J) (hj:j≤M) (hk:k≤j) (hl:l≤M-j):
    measure A n J (pair A M j k l)=common A M j k n*poch (A+l) n:=by
  rw [two_legs _ _ _ _ _ hj hk hl,map_smul,smul_eq_mul,
    three hA basis n (M-j-l) (j-k) l (by omega),cancel hA _ _ _ _ _ hj hk hl]

#print axioms observed
end
end AdS4CFT3.MellinOddKKMarkedBarnesCoefficient
