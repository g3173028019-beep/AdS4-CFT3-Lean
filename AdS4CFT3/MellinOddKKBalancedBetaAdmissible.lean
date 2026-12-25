import AdS4CFT3.MellinOddKKDirichletNodeFunctional
import AdS4CFT3.MellinOddKKPrimaryFourLegFactor
/-!
# Admissible signed finite beta moments at the lowest-spin descendant

The beta parameters in the terminating balanced radial sum need
not be positive. The physical calculation uses only finite
rising products; nonvanishing of the final denominator suffices
for all lower degrees. This extends the already proved finite
polynomial functional, without a density or analytic
continuation assumption.
-/
namespace AdS4CFT3.MellinOddKKBalancedBetaAdmissible
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKDirichletNodeFunctional (B rule node power)
noncomputable section

theorem below_nonzero {x:ℚ} {n k:ℕ} (H:poch x n≠0) (K:k≤n):
    poch x k≠0:=by
  intro Z
  apply H
  rw [←Nat.add_sub_of_le K,append,Z,zero_mul]

theorem next_nonzero {x:ℚ} {n k:ℕ} (H:poch x n≠0) (K:k<n):
    x+k≠0:=by
  have T:=below_nonzero H (show k+1≤n by omega)
  rw [poch] at T
  exact fun Z=>T (by rw [Z,zero_mul])

theorem raising {u v:ℚ} {n:ℕ} (H:poch (u+v) n≠0) (a b:ℕ)
    (K:a+b+1≤n):B u v a (b+1)=B u v a b-B u v (a+1) b:=by
  have D:poch (u+v) (a+b)≠0:=below_nonzero H (by omega)
  have Z:u+v+((a+b:ℕ):ℚ)≠0:=next_nonzero H (by omega)
  unfold B
  rw [show a+(b+1)=a+b+1 by omega,show a+1+b=a+b+1 by omega]
  simp only [poch]
  field_simp [D,Z]
  push_cast
  ring

theorem mixed {u v:ℚ} (n a b:ℕ) (H:poch (u+v) n≠0) (K:a+b≤n):
    rule n u v (fun i=>node i^a*(1-node i)^b)=B u v a b:=by
  induction b generalizing a with
  | zero=>simpa only [pow_zero,mul_one] using power (by omega:a≤n) u v
  | succ b ih =>
    have F:(fun i=>node i^a*(1-node i)^(b+1))=
      (fun i=>node i^a*(1-node i)^b)-(fun i=>node i^(a+1)*(1-node i)^b):=by
      funext i
      change node i^a*(1-node i)^(b+1)=node i^a*(1-node i)^b-node i^(a+1)*(1-node i)^b
      rw [pow_succ,pow_succ];ring
    rw [F,map_sub,ih a (by omega),ih (a+1) (by omega),raising H a b (by omega)]

/-- Exact terminating signed Vandermonde moment with the same
admissibility criterion as the physical finite beta ladders. -/
theorem alternating {u v:ℚ} (n:ℕ) (H:poch (u+v) n≠0):
    (∑k∈range (n+1),(-1:ℚ)^k*(n.choose k:ℚ)*B u v k 0)=B u v 0 n:=by
  have F:(fun i=>(1-node i)^n)=
      ∑k∈range (n+1),((-1:ℚ)^k*(n.choose k:ℚ)) • (fun i=>node i^k):=by
    funext i
    rw [show 1-node i= (-1:ℚ)*node i+1 by ring,add_pow]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,one_pow,mul_one,mul_pow]
    apply sum_congr rfl;intro k hk;ring
  have L:=congrArg (rule n u v) F
  rw [map_sum] at L
  have T:rule n u v (fun i=>(1-node i)^n)=B u v 0 n:=by
    simpa only [pow_zero,one_mul] using mixed n 0 n H (by omega)
  rw [T] at L
  rw [L]
  apply sum_congr rfl;intro k hk
  rw [map_smul,power (by have:=mem_range.mp hk;omega),smul_eq_mul]

#print axioms mixed
#print axioms alternating
end
end AdS4CFT3.MellinOddKKBalancedBetaAdmissible
