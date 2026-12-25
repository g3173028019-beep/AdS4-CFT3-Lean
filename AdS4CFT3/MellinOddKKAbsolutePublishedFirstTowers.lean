import AdS4CFT3.MellinOddKKAbsoluteLeadingFormula
import AdS4CFT3.MellinOddKKAllSpinFirstInward
import AdS4CFT3.MellinOddKKLoopPoleCalculus
/-!
# Absolute q=0 and q=1 Einstein ancillary coefficients at every physical spin

The two raw 22pp treeOPEForm formulae are those preserved in
MellinOddKKPublishedSpinTree from ACR 2207.11138v3, 3dnotebook2.nb
(SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661).
The present endpoint keeps the original orientation and actual
absolute gravity unit. No finite-spin comparisons or archived
candidate spectra are used; the all-spin Ward source theorems
proved in CP53 form the independent second side.
-/
namespace AdS4CFT3.MellinOddKKAbsolutePublishedFirstTowers
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFiniteTwistCutFrame (h f gravity)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKLoopPoleCalculus (half_step fact_step half_chain hpos fpos)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKAbsoluteLeadingFormula (closed)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

def sign (b:ℕ):ℚ:=(-1)^(b+2)

def rawLeading (b J:ℕ):ℚ:=
  let p:=oddCharge b
  sign b*2^(2*b+7)*p^2*f J*h (J+b+1)/(h J*f (J+b+1))

def rawFirst (b J:ℕ):ℚ:=
  let p:=oddCharge b;let j:ℚ:=J
  sign b*2^(2*b+6)*p*(p-1)*(p+2)*(1+2*j)*(10+3*p+2*j*(5+j+p))*f J*h (J+b+2)/
    ((7+2*j+2*p)*h (J+2)*f (J+b+2))

theorem half_as_poch (J:ℕ):h J=poch (1/2) J:=by
  have H:=half_chain 0 J
  simpa only [Nat.zero_add,Nat.cast_zero,zero_add,show h 0=1 by decide +kernel,one_mul] using H

theorem factorial_chain (n k:ℕ):f (n+k)=f n*poch ((n:ℚ)+1) k:=by
  induction k with
  | zero=>simp [poch]
  | succ k ih=>
    rw [←Nat.add_assoc,fact_step,ih,poch];push_cast;ring

theorem leading_factor (b J:ℕ):rawLeading b J= -(gravity b*closed (oddCharge b) J):=by
  have P:oddCharge b=2*(b:ℚ)+3:=rfl
  have E:(2:ℚ)^(2*b+7)=2^(2*b+3)*16:=by rw [show 2*b+7=(2*b+3)+4 by omega,pow_add];norm_num
  have S:(-1:ℚ)^(b+3)= -((-1)^(b+2)):=by rw [show b+3=(b+2)+1 by omega,pow_succ];ring
  unfold rawLeading sign gravity closed
  rw [E,S,show J+b+1=(b+1)+J by omega,half_chain,factorial_chain,half_as_poch J]
  unfold oddCharge f
  push_cast
  have A:(b:ℚ)+1+1/2=(2*(b:ℚ)+3)/2:=by ring
  have B:(b:ℚ)+1+1=(2*(b:ℚ)+3+1)/2:=by ring
  rw [A,B]
  have H:poch (1/2) J≠0:=(positive (by norm_num) _).ne'
  have G:poch ((2*(b:ℚ)+3+1)/2) J≠0:=(positive (by positivity) _).ne'
  field_simp [H,G] <;> ring

theorem gain (b J:ℕ):rawFirst b J=rawLeading b J*published J (oddCharge b):=by
  unfold rawFirst rawLeading published
  rw [show J+b+2=(J+b+1)+1 by omega,half_step (J+b+1),fact_step (J+b+1),
      show J+2=(J+1)+1 by omega,half_step (J+1),half_step J,
      show 2*b+7=(2*b+6)+1 by omega,pow_succ]
  unfold oddCharge;push_cast
  field_simp (disch:=first | positivity | exact (hpos _).ne' | exact (fpos _).ne') <;> ring

theorem leading_absolute (b l:ℕ):
    rawLeading b (2*l)= -(gravity b*spectrum (oddCharge b) 0 l):=by
  have P:oddCharge b=((2*b+3:ℕ):ℚ):=by unfold oddCharge;push_cast;ring
  rw [leading_factor,P,←MellinOddKKAbsoluteLeadingFormula.actual (2*b+3) l
    (by push_cast;linarith [Nat.cast_nonneg (α:=ℚ) b])]

theorem first_absolute (b l:ℕ):
    rawFirst b (2*l)= -(gravity b*spectrum (oddCharge b) 1 l):=by
  rw [gain,leading_absolute]
  have P:oddCharge b=((2*b+3:ℕ):ℚ):=by unfold oddCharge;push_cast;ring
  rw [P,MellinOddKKAllSpinFirstInward.actual (2*b+3) l (by push_cast;linarith [Nat.cast_nonneg (α:=ℚ) b])]
  ring

#print axioms leading_absolute
#print axioms first_absolute
end
end AdS4CFT3.MellinOddKKAbsolutePublishedFirstTowers
