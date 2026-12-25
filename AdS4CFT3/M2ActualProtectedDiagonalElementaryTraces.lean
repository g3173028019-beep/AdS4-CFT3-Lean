import AdS4CFT3.M2ActualProtectedDiagonalPowerTraces
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! # Exact degree-preserving generation of the actual diagonal trace images

Newton's recurrence expresses every elementary symmetric
polynomial of degree r in the same original degree-r trace
image: products of lower elementary and positive power sums
are represented by the actual physical block product, with
no change of total degree. In characteristic zero the
nonzero r is invertible. Finite products and scalar
multiplication stay within the exact total-degree image.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualProtectedDiagonalElementaryTraces
open Finset MvPolynomial
open M2ActualProtectedDiagonalTraceSpace (DiagPoly diagMap)
open M2ActualProtectedDiagonalPowerTraces (unit_in_range positive_power_sum_in_range actual_range_mul)
variable {N:ℕ}

abbrev image (N d:ℕ):Submodule ℂ (DiagPoly N):=LinearMap.range (diagMap N d)

theorem elementary_in_range (r:ℕ):esymm (Fin N) ℂ r∈image N r:=by
  induction r using Nat.strong_induction_on with
  | ind r IH=>
    by_cases Z:r=0
    · subst r
      simpa [esymm_zero] using (unit_in_range (N:=N))
    · have H:((r:ℂ) • esymm (Fin N) ℂ r)∈image N r:=by
        rw [smul_eq_C_mul,show (C (r:ℂ):DiagPoly N)=(r:DiagPoly N) by simp,mul_esymm_eq_sum]
        rw [show ((-1:DiagPoly N)^(r+1))=C ((-1:ℂ)^(r+1)) by simp,←smul_eq_C_mul]
        apply (image N r).smul_mem
        apply Submodule.sum_mem
        intro a ha
        have E:=Finset.mem_filter.mp ha
        have D:a.1+a.2=r:=Finset.mem_antidiagonal.mp E.1
        have K:0<a.2:=by omega
        rw [mul_assoc,show ((-1:DiagPoly N)^a.1)=C ((-1:ℂ)^a.1) by simp,←smul_eq_C_mul]
        apply (image N r).smul_mem
        rw [←D]
        exact actual_range_mul (IH a.1 E.2) (positive_power_sum_in_range a.2 K)
      have Q:((r:ℂ)⁻¹) • ((r:ℂ) • esymm (Fin N) ℂ r)∈image N r:=
        (image N r).smul_mem _ H
      rw [smul_smul,inv_mul_cancel₀ (by exact_mod_cast Z),one_smul] at Q
      exact Q

theorem actual_range_pow {d:ℕ} {f:DiagPoly N} (F:f∈image N d) (m:ℕ):
    f^m∈image N (d*m):=by
  induction m with
  | zero=>simpa using (unit_in_range (N:=N))
  | succ m IH=>
    rw [pow_succ,Nat.mul_succ]
    exact actual_range_mul IH F

theorem actual_range_product {I:Type*} (s:Finset I) (f:I→DiagPoly N) (d:I→ℕ)
    (H:∀i∈s,f i∈image N (d i)):
    (∏i∈s,f i)∈image N (∑i∈s,d i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (unit_in_range (N:=N))
  | insert i s Hi IH=>
    rw [Finset.prod_insert Hi,Finset.sum_insert Hi]
    exact actual_range_mul (H i (Finset.mem_insert_self _ _))
      (IH (fun j J=>H j (Finset.mem_insert_of_mem J)))

end M2ActualProtectedDiagonalElementaryTraces
#print axioms AdS4CFT3.M2ActualProtectedDiagonalElementaryTraces.elementary_in_range
