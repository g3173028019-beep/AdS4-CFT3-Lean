import AdS4CFT3.MellinOddKKMarkedBarnesCoefficient
import AdS4CFT3.MellinOddKKPrimaryBarnesOrthogonality
/-!
# A single Newton difference for every marked Mack-Barnes shell

After the opposite-side Barnes integration the exact l sum is the
(M−j)-th finite difference of (A+m)_n. This vanishes for n<M−j,
without assuming a light-cone conformal-block ansatz. The finite
remaining k sum remembers the mixed Ward rows and their signs.
-/
namespace AdS4CFT3.MellinOddKKMarkedSpinTriangle
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKDescendantColumnReadout (two)
open MellinOddKKMixedLegBarnesMoment (RisingBasis measure)
open MellinOddKKMarkedBarnesCoefficient (pair common observed)
open MellinOddKKChargeReadout (newton₀)
noncomputable section

def bin (T:ℚ) (M j k l:ℕ):ℚ:=
  (j.choose k:ℚ)*((M-j).choose l:ℚ)*(-1:ℚ)^(j-k+l)*B T T k 0

def outer (A T:ℚ) (M j k n:ℕ):ℚ:=
  (j.choose k:ℚ)*(-1:ℚ)^(j-k)*B T T k 0*common A M j k n

theorem split (A T:ℚ) (M j:ℕ):
    (fun m:ℕ=>two M j T (A+m) (-(m:ℚ)))=
      ∑k∈range (j+1),∑l∈range (M-j+1),bin T M j k l • pair A M j k l:=by
  funext m
  simp only [two,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,bin,pair]
  apply sum_congr rfl;intro k hk;apply sum_congr rfl;intro l hl;ring

theorem row {A:ℚ} (hA:0<A) {J:ℕ} (basis:RisingBasis J) (T:ℚ) (M j k n:ℕ)
    (hM:M≤J) (hj:j≤M) (hk:k≤j):
    (∑l∈range (M-j+1),bin T M j k l*measure A n J (pair A M j k l))=
      outer A T M j k n*((M-j).factorial*newton₀ (fun m=>poch (A+m) n) (M-j)):=by
  have F (l:ℕ) (hl:l≤M-j):
      bin T M j k l*measure A n J (pair A M j k l)=
        outer A T M j k n*((-1:ℚ)^l*((M-j).choose l:ℚ)*poch (A+l) n):=by
    rw [observed hA basis M j k l n hM hj hk hl];unfold bin outer;rw [pow_add];ring
  rw [sum_congr rfl (fun l hl=>F l (by have:=mem_range.mp hl;omega)),←mul_sum]
  congr 1;unfold newton₀;field_simp

def projection (A T:ℚ) (M j n:ℕ):ℚ:=
  (∑k∈range (j+1),outer A T M j k n)*
    ((M-j).factorial*newton₀ (fun m=>poch (A+m) n) (M-j))

theorem physical {A:ℚ} (hA:0<A) {J:ℕ} (basis:RisingBasis J) (T:ℚ) (M j n:ℕ)
    (hM:M≤J) (hj:j≤M):
    measure A n J (fun m:ℕ=>two M j T (A+m) (-(m:ℚ)))=projection A T M j n:=by
  rw [split];simp only [map_sum,map_smul,smul_eq_mul]
  unfold projection;rw [sum_mul]
  apply sum_congr rfl;intro k hk
  exact row hA basis T M j k n hM hj (by have:=mem_range.mp hk;omega)

theorem cutoff {A:ℚ} (hA:0<A) {J:ℕ} (basis:RisingBasis J) (T:ℚ) (M j n:ℕ)
    (hM:M≤J) (hj:j≤M) (zero:newton₀ (fun m=>poch (A+m) n) (M-j)=0):
    measure A n J (fun m:ℕ=>two M j T (A+m) (-(m:ℚ)))=0:=by
  rw [physical hA basis T M j n hM hj,projection,zero,mul_zero,mul_zero]

#print axioms physical
end
end AdS4CFT3.MellinOddKKMarkedSpinTriangle
