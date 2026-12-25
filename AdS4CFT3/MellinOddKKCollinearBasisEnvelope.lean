import AdS4CFT3.MellinOddKKCollinearRationalBasis
import AdS4CFT3.MellinOddKKPhysicalCollinearKernel
/-!
# Identify every polynomial basis wave with a standard collinear block

The common-envelope relation is deduced from the exact marked-shell
identity at zero column marks, not independently posited. The
triangular polynomial basis wave s+k is precisely the unit
hypergeometric leading block of spin s+k times its known absolute
Pochhammer normalization. This includes the absent Taylor orders.
-/
namespace AdS4CFT3.MellinOddKKCollinearBasisEnvelope
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKMarkedCollinearPolynomial (mark bare envelope rising normalized exact_bare)
open MellinOddKKCollinearRationalBasis (wave)
open MellinOddKKPhysicalCollinearKernel (kernel)
noncomputable section

def unit (A:ℚ) (L n:ℕ):ℚ:=
  if L≤n then poch A n^2/((n-L).factorial*poch (2*A) (L+n)) else 0

theorem absolute {A:ℚ} (hA:0<A) (L n:ℕ):
    unit A L n=(poch A L^2/poch (2*A) (2*L))*kernel A L n:=by
  unfold unit kernel;split_ifs with H
  · have P:poch A n=poch A L*poch (A+L) (n-L):=by
      rw [←append,show L+(n-L)=n by omega]
    have Q:poch (2*A) (L+n)=poch (2*A) (2*L)*poch (2*(A+L)) (n-L):=by
      rw [show 2*(A+L)=2*A+((2*L:ℕ):ℚ) by push_cast;ring,←append,
        show 2*L+(n-L)=L+n by omega]
    rw [P,Q];simp only [div_eq_mul_inv,mul_inv_rev];ring
  · simp

theorem mark_wave (A:ℚ) (s J L:ℕ) (SL:s≤L) (LJ:L≤J):
    mark A s J L 0 0=C ((-1:ℚ)^L)*wave (2*(A+s)) (J-s) (L-s):=by
  unfold mark wave
  simp only [Nat.sub_zero,Nat.sub_self]
  have H:2*(A+s)+((L-s:ℕ):ℚ)=2*A+L+s:=by rw [Nat.cast_sub SL];ring
  rw [H,show J-s-(L-s)=J-L by omega]
  simp only [rising,ascPochhammer_zero,one_comp,mul_one]
  ring

theorem bare_unit {A:ℚ} (hA:0<A) (L n:ℕ):
    bare A L 0 0 n=(-1:ℚ)^L*unit A L n:=by
  by_cases H:L≤n
  · rw [exact_bare hA L 0 0 n (by omega) (by omega) (by omega)]
    simp only [Nat.sub_zero,Nat.add_zero,unit,ite_eq_left H];ring
  · unfold bare unit;rw [Nat.sub_zero,ite_eq_left (by omega),ite_eq_right H,mul_zero]

theorem envelope_wave {A:ℚ} (hA:0<A) {s J L n:ℕ} (SL:s≤L) (LJ:L≤J) (SN:s≤n):
    envelope A s J n*(wave (2*(A+s)) (J-s) (L-s)).eval ((n-s:ℕ):ℚ)=unit A L n:=by
  have H:=normalized hA s J L 0 0 n (by omega) LJ (by omega) (by omega) SN
  rw [bare_unit hA,mark_wave A s J L SL LJ,eval_mul,eval_C] at H
  apply mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1:ℚ)≠0))
  linear_combination (norm:=ring) -H

theorem physical_basis {A:ℚ} (hA:0<A) {s J k n:ℕ} (K:k≤J-s) (SJ:s≤J) (SN:s≤n):
    envelope A s J n*(wave (2*(A+s)) (J-s) k).eval ((n-s:ℕ):ℚ)=
      (poch A (s+k)^2/poch (2*A) (2*(s+k)))*kernel A (s+k) n:=by
  have H:=envelope_wave hA (s:=s) (J:=J) (L:=s+k) (n:=n) (by omega) (by omega) SN
  rw [show s+k-s=k by omega,absolute hA] at H
  exact H

#print axioms envelope_wave
#print axioms physical_basis
end
end AdS4CFT3.MellinOddKKCollinearBasisEnvelope
