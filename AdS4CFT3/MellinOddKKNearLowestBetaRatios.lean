import AdS4CFT3.MellinOddKKBetaReciprocalShiftRatios
import AdS4CFT3.MellinOddKKShiftedBetaLowTilt
/-!
# Three live-mark beta ratios for the near-lowest shell

All three nonzero marks at displacement two can use the
same physical symmetric even moment. The unit and quadratic
tilt formulas are combined with the exact neighboring degree
ratios of the reciprocal beta convolution. Thus the remaining
readout contains only a single common rising-product factor.
-/
namespace AdS4CFT3.MellinOddKKNearLowestBetaRatios
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBetaShiftedDifference (shifted)
open MellinOddKKShiftedBetaLowTilt (e0 e2 o1)
open MellinOddKKPrimaryAngularNormalization (positive)
noncomputable section
local notation "R" => MellinOddKKWeightedBetaEvenShift.rec

theorem symmetric {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    shifted u v v (2*d)=e0 u v d:=by
  rw [MellinOddKKBetaShiftedDifference.even_exact hu hv]
  unfold e0 MellinOddKKWeightedBetaEvenShift.rec
  rw [show u+1/2+(v+1/2)+d-1=u+v+d by ring,show (1/4:ℚ)=(4:ℚ)⁻¹ by norm_num]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

def two_factor (u v:ℚ) (d:ℕ):ℚ:=
  (2*v+1)/(2*(v+1))*(2-v*(u+v+2*d)/((u+v+d)*(v+d+1/2)))

theorem two_even {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    shifted u (v+2) v (2*d)=e0 u v d*two_factor u v d:=by
  rw [MellinOddKKShiftedBetaLowTilt.two_even hu hv]
  unfold e0 e2 two_factor
  rw [show v+3/2=v+1/2+1 by ring,
    MellinOddKKBetaReciprocalShiftRatios.same_degree (by positivity:0<u+1/2)
      (by positivity:0<v+1/2) (by linarith:1<(u+1/2)+(v+1/2))]
  rw [show u+1/2+(v+1/2)+2*(d:ℚ)-1=u+v+2*d by ring,
    show u+1/2+(v+1/2)+d-1=u+v+d by ring,
    show v+1/2+d=v+d+1/2 by ring]
  field_simp (disch:=positivity) <;> ring

def odd_factor (u v:ℚ) (d:ℕ):ℚ:=
  2*(u+d-1/2)*(v+1/2)/((u+v+d)*(v+d+1/2))

theorem one_odd_lower {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    shifted u (v+1+1) (v+1) (2*d+1)=e0 u v (d+1)*odd_factor u v (d+1):=by
  rw [MellinOddKKShiftedBetaLowTilt.one_odd hu (by positivity:0<v+1)]
  unfold e0 o1 odd_factor
  rw [show v+1+3/2=v+1/2+2 by ring,
    MellinOddKKBetaReciprocalShiftRatios.lower_degree (by positivity:0<u+1/2)
      (by positivity:0<v+1/2)]
  rw [show (1/2:ℚ)^(2*d+1)=((1/4:ℚ)^d)*(1/2) by rw [pow_succ,pow_mul];norm_num,
    pow_succ,show poch (1/2) (d+1)=(1/2+d)*poch (1/2) d by rfl]
  push_cast
  rw [show u+1/2+(v+1/2)+d=u+v+d+1 by ring,
    show v+1/2+d+1=v+d+1+1/2 by ring,
    show v+1/2+1=v+1+1/2 by ring]
  field_simp (disch:=positivity) <;> ring

def lower_factor (u v:ℚ) (d:ℕ):ℚ:=
  4/(d-1/2)*(u+d-1/2)*(v+1/2)*(v+3/2)/
    ((u+v+d)*(v+d+1/2))

theorem zero_even_lower {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    shifted u (v+2) (v+2) (2*d)=e0 u v (d+1)*lower_factor u v (d+1):=by
  rw [symmetric hu (by positivity:0<v+2)]
  unfold e0 lower_factor
  rw [show v+2+1/2=v+1/2+2 by ring,
    MellinOddKKBetaReciprocalShiftRatios.lower_degree (by positivity:0<u+1/2)
      (by positivity:0<v+1/2),pow_succ,show poch (1/2) (d+1)=(1/2+d)*poch (1/2) d by rfl]
  push_cast
  rw [show u+1/2+(v+1/2)+d=u+v+d+1 by ring,
    show v+1/2+d+1=v+d+1+1/2 by ring,
    show v+1/2+1=v+3/2 by ring,show (d:ℚ)+1-1/2=d+1/2 by ring]
  field_simp (disch:=positivity) <;> ring

#print axioms two_even
#print axioms one_odd_lower
#print axioms zero_even_lower
end
end AdS4CFT3.MellinOddKKNearLowestBetaRatios
