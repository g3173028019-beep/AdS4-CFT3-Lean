import AdS4CFT3.MellinOddKKLowestPlusFourRelativeShell
/-!
# Exact grouping of the five top marks in the third-lowest shell

Use c=z+D, l=M−2D, a=c+l.  On every physical shell these
quantities are independent of the outer radial index, so
the finite inverse can be regrouped by its true top-mark
index h before any rational simplification.
-/
namespace AdS4CFT3.MellinOddKKThirdLowShellGroups
open Finset
open MellinOddKKFourTiltRelativeSmall (relative)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKLowestPlusFourRelativeShell (shellRatio obsRatio relMark)
open MellinOddKKLowTiltFivePhysicalMark (markRatio)
open MellinOddKKClosedCollinearInverse (scalar)
noncomputable section

def group (c l:ℚ) (D h:ℕ):ℚ:=
    ∑x∈range (5-h),(-1:ℚ)^(4-(x+h))*((4:ℕ).choose (x+h):ℚ)*
      poch (2*(c+l)+(x+h:ℕ)) 3*((x+h:ℕ).descFactorial h:ℚ)/
      poch (2*(c+l)+(x+h:ℕ)) h*
      relative (c-D-1/2) (c+l) D h x

def closed (c l d:ℚ):ℕ→ℚ
  | 0=>64*d*(c - 2)*(c - 1)*(c + l)*(d - 1)*(c + l + 1)*(2*c + 2*l + 1)/((4*c + 2*l - 1)*(4*c + 2*l + 1)*(2*c + 2*d + 2*l + 1)*(2*c + 2*d + 2*l + 3))
  | 1=>(c - 1)*(128*c - 256)*(d - 1)*(c + l + 1)*(2*c + 2*l + 1)*(2*c + 2*l + 3)/((4*c + 2*l - 1)*(4*c + 2*l + 1)*(2*c + 2*d + 2*l + 1)*(2*c + 2*d + 2*l + 3))
  | 2=>(c - 1)*(768*c - 1536)*(d - 1)*(c + l + 2)*(2*c + 2*l + 1)*(2*c + 2*l + 3)/((2*d - 1)*(4*c + 2*l - 1)*(4*c + 2*l + 1)*(2*c + 2*d + 2*l + 1)*(2*c + 2*d + 2*l + 3))
  | 3=>(c - 1)*(768*c - 1536)*(2*c + 2*l + 1)*(2*c + 2*l + 3)*(2*c + 2*l + 5)/((2*d - 1)*(4*c + 2*l - 1)*(4*c + 2*l + 1)*(2*c + 2*d + 2*l + 1)*(2*c + 2*d + 2*l + 3))
  | 4=>(c - 1)*(1536*c - 3072)*(2*c + 2*l + 1)*(2*c + 2*l + 3)*(2*c + 2*l + 5)/((2*d - 3)*(2*d - 1)*(4*c + 2*l - 1)*(4*c + 2*l + 1)*(2*c + 2*d + 2*l + 1)*(2*c + 2*d + 2*l + 3))
  | _=>0


theorem obs_explicit (z:ℚ) (M D x:ℕ) (H:2≤D) (X:x≤4):
    obsRatio z M D x=∑h∈range (x+1),relMark z M D x h:=by
  unfold obsRatio
  rw [min_eq_left (by omega)]
  interval_cases x <;> simp only [sum_range_succ, sum_range_zero,zero_add] <;>
    simp only [Nat.add_zero,Nat.zero_add] <;>
    repeat' first | rw [show 2*D-(2*D-0)=0 by omega] |
      rw [show 2*D-(2*D-1)=1 by omega] |
      rw [show 2*D-(2*D-2)=2 by omega] |
      rw [show 2*D-(2*D-3)=3 by omega] |
      rw [show 2*D-(2*D-4)=4 by omega]
  all_goals
    repeat' first | rw [show 2*D-(2*D-1+1)=0 by omega] |
      rw [show 2*D-(2*D-2+1)=1 by omega] |
      rw [show 2*D-(2*D-2+2)=0 by omega] |
      rw [show 2*D-(2*D-3+1)=2 by omega] |
      rw [show 2*D-(2*D-3+2)=1 by omega] |
      rw [show 2*D-(2*D-3+3)=0 by omega] |
      rw [show 2*D-(2*D-4+1)=3 by omega] |
      rw [show 2*D-(2*D-4+2)=2 by omega] |
      rw [show 2*D-(2*D-4+3)=1 by omega] |
      rw [show 2*D-(2*D-4+4)=0 by omega]
    ring

theorem regroup (z:ℚ) (M D:ℕ) (H:2*D≤M) (D2:2≤D):
    shellRatio z M D=scalar (z+D) (M-2*D) 4*
      ∑h∈range 5,markRatio z M D h*group (z+D) ((M-2*D:ℕ):ℚ) D h:=by
  unfold shellRatio
  dsimp only
  congr 1
  have E:(∑x∈range 5,(-1:ℚ)^(4-x)*((4:ℕ).choose x:ℚ)*poch (2*(z+D+((M-2*D:ℕ):ℚ))+x) 3*obsRatio z M D x)=
      ∑x∈range 5,(-1:ℚ)^(4-x)*((4:ℕ).choose x:ℚ)*poch (2*(z+D+((M-2*D:ℕ):ℚ))+x) 3*
        (∑h∈range (x+1),relMark z M D x h):=by
    apply sum_congr rfl;intro x hx
    rw [obs_explicit z M D x D2 (by have:=mem_range.mp hx;omega)]
  rw [E]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  unfold group relMark
  norm_num [sum_range_succ,Nat.descFactorial,Nat.choose]
  ring

#print axioms regroup
end
end AdS4CFT3.MellinOddKKThirdLowShellGroups
