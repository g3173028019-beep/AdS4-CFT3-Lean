import AdS4CFT3.MellinOddKKThirdLowShellGroups
/-!
# The exact polynomial of the five grouped physical marker terms

Clear the four spin denominators and the two depth factors before
combining the actual Newton markers, rather than expanding the
original reciprocal beta ladders. The resulting polynomial factors
entirely into physical shell parameters. This is a general identity
of the original five top-deficit ratios, not a fit at fixed charge.
-/
namespace AdS4CFT3.MellinOddKKThirdLowShellPolynomial
open Finset
open MellinOddKKNewtonTopThreeRatios (numerator)
open MellinOddKKNewtonTopFiveRatios (R3 R4)
open MellinOddKKThirdLowShellGroups (closed)
open MellinOddKKLowTiltFivePhysicalMark (markRatio)
noncomputable section

def spinDen (l:ℚ):ℚ:=(l+1)*(l+2)*(l+3)*(l+4)
def depDen (d:ℚ):ℚ:=(2*d-1)*(2*d-3)
def common (c l d:ℚ):ℚ:=
  (c-2)*(c-1)*(2*(c+l)+1)/
    ((4*c+2*l-1)*(4*c+2*l+1)*(2*c+2*l+2*d+1)*(2*c+2*l+2*d+3))

def cleared (c l d:ℚ):ℕ→ℚ
  | 0=>64*d*(d-1)*(c+l)*(c+l+1)*depDen d*spinDen l
  | 1=> -128*d*(d-1)*(c+l+1)*(2*(c+l)+3)*depDen d*spinDen l
  | 2=>768*(d-1)*(c+l+2)*(2*(c+l)+3)*(2*d-3)*(l+3)*(l+4)*
      numerator (c-d) (l+2*d) d
  | 3=>768*(2*(c+l)+3)*(2*(c+l)+5)*(2*d-3)*(l+4)*R3 (c-d) (l+2*d) d
  | 4=>1536*(2*(c+l)+3)*(2*(c+l)+5)*R4 (c-d) (l+2*d) d
  | _=>0

def factor (c l d:ℚ):ℚ:=
  192*d*(d-1)*(c+l+d)*(c+l+d+1)*(2*c+l-1)*(2*c+l)*(2*c+l+1)*(2*c+l+2)

set_option maxHeartbeats 3000000 in
theorem polynomial (c l d:ℚ):∑h∈range 5,cleared c l d h=factor c l d:=by
  norm_num [Finset.sum_range_succ,cleared,depDen,spinDen,numerator,R3,R4,factor]
  ring

theorem term {c l d:ℚ} (hc:d+1/2<c) (hl:0≤l) (hd:2≤d) (h:ℕ) (H:h≤4):
    markRatio (c-d) (l+2*d) d h*closed c l d h=common c l d/(depDen d*spinDen l)*cleared c l d h:=by
  have C:0<c:=by linarith
  have A:0<c+l:=by linarith
  have W:0<4*c+2*l-1:=by linarith
  -- Keep the already-checked original Newton polynomials opaque.
  generalize N:numerator (c-d) (l+2*d) d=n
  generalize R:R3 (c-d) (l+2*d) d=r
  generalize Q:R4 (c-d) (l+2*d) d=q
  interval_cases h <;> simp only [markRatio,closed,common,depDen,spinDen,cleared] <;>
    try rw [show l+2*d-2*d=l by ring] <;>
    try rw [N,R,Q]
  all_goals
    try rw [N]
    try rw [R]
    try rw [Q]
    field_simp (disch:=first | positivity | linarith) <;> ring

theorem exact {c l d:ℚ} (hc:d+1/2<c) (hl:0≤l) (hd:2≤d):
    (∑h∈range 5,markRatio (c-d) (l+2*d) d h*closed c l d h)=
      common c l d/(depDen d*spinDen l)*factor c l d:=by
  rw [sum_congr rfl (fun h hh=>term hc hl hd h (by have:=mem_range.mp hh;omega)),←mul_sum,polynomial]

#print axioms polynomial
#print axioms exact
end
end AdS4CFT3.MellinOddKKThirdLowShellPolynomial
