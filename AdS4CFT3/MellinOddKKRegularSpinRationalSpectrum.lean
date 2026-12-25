import AdS4CFT3.MellinOddKKRegularSpinRationalTransfer
import AdS4CFT3.MellinOddKKAllDepthRelativePrimary
import AdS4CFT3.MellinOddKKAllBarePolePositiveFormula
/-!
# Exact symbolic regular-spin primary recurrence

For J≥2q every earlier spin in the true triangular subtraction
is also regular at its required inward depth. Thus the complete
normalized tree primary is a rational function of J at fixed
physical charge/depth, given by an explicit decreasing recursion
of rational expressions. The theorem attaches it directly to
the actual original spectrum for every such physical even J.
Finite exceptional clipped spins are evaluated by the separately
proved all-clipped algorithm, never by extrapolation.
-/
namespace AdS4CFT3.MellinOddKKRegularSpinRationalSpectrum
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (a₀ B₀ spectrum ward₀)
open MellinOddKKFirstRadialPublishedFactor (shiftA ward)
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKRegularSpinRationalTransfer (wave)
noncomputable section

def pole (x J:ℚ) (t:ℕ):ℚ:=
    poch (x-t) t*poch x t/(x*poch (x+J-t) t*poch (x+J+1) t)

def raw (p:ℚ) (q:ℕ) (J:ℚ):ℚ:=
  radialProduct (a₀ p) J q*
    ∑k∈range (q+1),MellinOddKKAllBarePolePositiveFormula.short p q k*
      pole (B₀ p+q) J (q-k)

theorem raw_exact {p:ℚ} (hp:1<p) (q l:ℕ):
    MellinOddKKAllBarePoleCoefficients.normalized p q l=raw p q (2*l:ℕ):=by
  unfold MellinOddKKAllBarePoleCoefficients.normalized raw
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [←MellinOddKKAllBarePoleCoefficients.exact_bare,
    MellinOddKKAllBarePolePositiveFormula.exact hp q k (by have:=mem_range.mp hk;omega)]
  rfl

def coefficient (p:ℚ) (q:ℕ) (J:ℚ):ℚ:=
    raw p q J-∑i:Fin q,∑k∈range (q-i.val+1),
       spinProduct (a₀ p) J k*coefficient p i.val (J+2*k)*
        wave (a₀ p+i.val) (J+2*k) (q-i.val) k
termination_by q
decreasing_by exact i.isLt

theorem coefficient_exact (p q l:ℕ) (hp:1<(p:ℚ)) (H:q≤l):
    MellinOddKKAllDepthNormalizedPhysicalSpectrum.coefficient p q l=coefficient p q (2*l:ℕ):=by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q IH=>
    rw [MellinOddKKAllDepthNormalizedPhysicalSpectrum.coefficient,
      coefficient,raw_exact hp]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k hk
    have K:k≤q-i.val:=by have:=mem_range.mp hk;omega
    have R:q-i.val≤l+k:=by omega
    have I:i.val≤l+k:=by omega
    have T:=MellinOddKKRegularSpinRationalTransfer.exact (a₀ p+i.val) (l+k) (q-i.val) k R K
    rw [show l+k-k=l by omega] at T
    rw [IH i.val i.isLt (l+k) I,T]
    push_cast
    rw [show (2:ℚ)*(l+k)=2*l+2*k by ring]

def head (p J:ℚ) (q:ℕ):ℚ:=ward (p+2*q) J/(16^q*ward p J)

theorem head_exact (p:ℚ) (q J:ℕ):
    MellinOddKKAllDepthRelativePrimary.headRatio p q J=head p J q:=rfl

def gain (p J:ℚ) (q:ℕ):ℚ:=coefficient p q J/head p J q

theorem actual (p q l:ℕ) (hp:1<(p:ℚ)) (H:q≤l):
    spectrum p q l=spectrum p 0 l*gain p (2*l:ℕ) q:=by
  rw [MellinOddKKAllDepthRelativePrimary.actual p q l hp]
  unfold MellinOddKKAllDepthRelativePrimary.gain gain
  rw [coefficient_exact p q l hp H,head_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKRegularSpinRationalSpectrum
