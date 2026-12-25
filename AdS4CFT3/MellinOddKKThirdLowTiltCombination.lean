import AdS4CFT3.MellinOddKKThirdLowShellGroups
/-!
# Low-degree finite inverse combinations before reciprocal ladder expansion

In the first three grouped deficits the original finite inverse
reduces to a three-term or a two-term combination of the reciprocal
Vandermonde ratios. Prove the finite cancellation holding the actual
ratio values opaque, then evaluate those contiguous ratios separately.
This avoids a huge expanded rational denominator.
-/
namespace AdS4CFT3.MellinOddKKThirdLowTiltCombination
open Finset
open MellinOddKKThirdLowShellGroups (group)
open MellinOddKKFourTiltRelativeSmall
open MellinOddKKFourTiltRelativeProducts
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem zero (c l:ℚ) (D:ℕ) (hc:(D:ℚ)+1/2<c) (hl:0≤l):
    group c l D 0=
      4*(c+l)*(c+l+1)*ladder D 0*
      ((2*(c+l)+1)*R (c-D-1/2) (c+l) D 0 0-
       (4*(c+l)+6)*R (c-D-1/2) (c+l) D 1 0+
       (2*(c+l)+5)*R (c-D-1/2) (c+l) D 2 0):=by
  have A:0<c+l:=by linarith [Nat.cast_nonneg (α:=ℚ) D]
  norm_num [group,sum_range_succ,relative,evenRel,E0,E2,E4,poch,Nat.choose]
  generalize R (c-D-1/2) (c+l) D 0 0=b0
  generalize R (c-D-1/2) (c+l) D 1 0=b1
  generalize R (c-D-1/2) (c+l) D 2 0=b2
  set a:=c+l
  -- The outer polynomial inverse telescopes before any beta ratio is opened.
  field_simp (disch:=positivity) <;> ring

theorem one (c l:ℚ) (D:ℕ) (H:2≤D) (hc:(D:ℚ)+1/2<c) (hl:0≤l):
    group c l D 1=
      4*(c+l+1)*(2*(D:ℚ)-1)*ladder D 1*
        (R (c-D-1/2) (c+l) D 2 1-R (c-D-1/2) (c+l) D 3 1):=by
  have A:0<c+l:=by linarith [Nat.cast_nonneg (α:=ℚ) D]
  have H1:1≤D:=by omega
  norm_num [group,sum_range_succ,relative,oddRel,O1,O3,oddPref,poch,Nat.choose,Nat.cast_sub H1]
  generalize R (c-D-1/2) (c+l) D 2 1=b0
  generalize R (c-D-1/2) (c+l) D 3 1=b1
  set a:=c+l
  field_simp (disch:=positivity) <;> ring

theorem two (c l:ℚ) (D:ℕ) (H:2≤D) (hc:(D:ℚ)+1/2<c) (hl:0≤l):
    group c l D 2=
      24*(c+l+2)*ladder D 1*
        (R (c-D-1/2) (c+l) D 2 1-R (c-D-1/2) (c+l) D 3 1):=by
  have A:0<c+l:=by linarith [Nat.cast_nonneg (α:=ℚ) D]
  norm_num [group,sum_range_succ,relative,evenRel,E0,E2,poch,Nat.choose]
  generalize R (c-D-1/2) (c+l) D 2 1=b0
  generalize R (c-D-1/2) (c+l) D 3 1=b1
  set a:=c+l
  field_simp (disch:=positivity) <;> ring

#print axioms zero
#print axioms one
#print axioms two
end
end AdS4CFT3.MellinOddKKThirdLowTiltCombination
