import AdS4CFT3.D4FluxHopfLensCharacterOrbit
import Mathlib.Algebra.Ring.GeomSum

/-! # The actual finite deck average equals the coefficient projector

For a character of the geometric circle, its cyclic average over
k deck turns is one precisely when k divides the charge difference,
and zero otherwise, from the finite geometric sum. Applying this
coefficient-by-coefficient identifies the action of the literal
group average on actual polynomials with CP52's verified charge
mask. There is no replacement of a projection by an assumed
selection rule. -/
noncomputable section
namespace AdS4CFT3.D4FluxHopfFiniteCharacterAverage
open D4FluxActualHopfChargeEvaluation (phase phase_add phase_time_add phase_time_zero phase_zero phase_nat_mul)
open D4FluxHopfLensCharacterOrbit (angle deck_phase_iff rotatedPolynomial coeff_rotated coefficientPhase)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxRaritaHopfNullClifford (vectorWeight)
open D4FluxRaritaHopfPolynomialCharge (totalWeight Ex)
open D4FluxRaritaHopfPolynomialProjection (mask coeff_mask)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial

theorem phase_time_nat (q:ℤ) (n:ℕ) (t:ℝ):phase q ((n:ℝ)*t)=phase q t^n:=by
  induction n with
  | zero=>simp [phase_time_zero]
  | succ n IH=>rw [Nat.cast_succ,add_mul,one_mul,phase_time_add,IH,pow_succ]
theorem phase_root {k:ℕ} (hk:0<k) (q:ℤ):phase q (angle k)^k=1:=by
  rw [←phase_nat_mul,show (1:ℂ)=phase 0 (angle k) from (phase_zero _).symm]
  exact (deck_phase_iff hk _ _).mpr ⟨q,by ring⟩

theorem finite_sum {k:ℕ} (hk:0<k) (q:ℤ):
    (∑j∈Finset.range k,phase q ((j:ℝ)*angle k))=
      if (k:ℤ)∣q then (k:ℂ) else 0:=by
  simp_rw [phase_time_nat]
  by_cases h:(k:ℤ)∣q
  · have E:phase q (angle k)=1:=by
      rw [show (1:ℂ)=phase 0 (angle k) from (phase_zero _).symm]
      exact (deck_phase_iff hk q 0).mpr (by simpa using h)
    simp [h,E]
  · have E:phase q (angle k)≠1:=by
      intro H
      apply h
      have Z:= (deck_phase_iff hk q 0).mp (by simpa [phase_zero] using H)
      simpa using Z
    rw [if_neg h]
    have G:=geom_sum_mul (phase q (angle k)) k
    rw [phase_root hk q,sub_self] at G
    exact (mul_eq_zero.mp G).resolve_right (sub_ne_zero.mpr E)

theorem normalized {k:ℕ} (hk:0<k) (q:ℤ):
    (k:ℂ)⁻¹*(∑j∈Finset.range k,phase q ((j:ℝ)*angle k))=
      if (k:ℤ)∣q then 1 else 0:=by
  rw [finite_sum hk]
  by_cases h:(k:ℤ)∣q <;>simp [h,show (k:ℂ)≠0 by exact_mod_cast hk.ne']

def polynomialAverage (k:ℕ) (m:ℤ) (i:Axis) (f:F):F:=
  (k:ℂ)⁻¹ • ∑j∈Finset.range k,phase (-m) ((j:ℝ)*angle k) • rotatedPolynomial i ((j:ℝ)*angle k) f

theorem average_mask {k:ℕ} (hk:0<k) (m:ℤ) (i:Axis) (f:F):
    polynomialAverage k m i f=mask (fun q=>(k:ℤ)∣q+vectorWeight i-m) f:=by
  funext c s;ext e
  simp only [polynomialAverage,Pi.smul_apply,Finset.sum_apply,MvPolynomial.coeff_smul,MvPolynomial.coeff_sum,
    coeff_rotated,coefficientPhase,smul_eq_mul,coeff_mask]
  simp_rw [←mul_assoc,←phase_add,show -m+(totalWeight c s e+vectorWeight i)=totalWeight c s e+vectorWeight i-m by ring]
  rw [←Finset.sum_mul,←mul_assoc,normalized hk]
  split <;>simp_all
end D4FluxHopfFiniteCharacterAverage
#print axioms AdS4CFT3.D4FluxHopfFiniteCharacterAverage.normalized
#print axioms AdS4CFT3.D4FluxHopfFiniteCharacterAverage.average_mask
