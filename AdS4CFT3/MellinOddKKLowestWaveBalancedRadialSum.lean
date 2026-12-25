import AdS4CFT3.MellinOddKKBalancedBetaSaalschuetz
/-!
# Exact balanced radial sum after lowest-wave normalization

The physical radial shell factors reduce to one finite balanced
convolution. The two complementary rising products are paired
with the actual signed beta denominators by finite reflection.
This establishes the required physical charge-independent
cancellation without extrapolating measured small depths.
-/
namespace AdS4CFT3.MellinOddKKLowestWaveBalancedRadialSum
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive reflected)
open MellinOddKKBalancedBetaSaalschuetz (complementary physical_ratio)
open MellinOddKKBalancedBetaAdmissible (below_nonzero)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

def parameter (J d:ℕ):ℚ:=J+1/2-d

def term (A:ℚ) (J d r:ℕ):ℚ:=
  (d.choose r:ℚ)*poch (1/2) (d-r)*poch (parameter J d) (d-r)*
    poch (A-1/2) r*poch (A+J+1/2-r) r

theorem exact {A:ℚ} (hA:1/2<A) (J d:ℕ) (H:2*d≤J):
    (∑r∈range (d+1),term A J d r)=poch A d*poch (A+J-d) d:=by
  let b:=parameter J d
  have J0:(2:ℚ)*d≤J:=by exact_mod_cast H
  have bp:0<b:=by unfold b parameter;linarith [Nat.cast_nonneg (α:=ℚ) d]
  have B0:poch b d≠0:=(positive bp _).ne'
  have P0:poch (1/2) d≠0:=(positive (by norm_num) _).ne'
  have U:poch (1/2-d) d≠0:=by rw [show (1/2:ℚ)-d=1-1/2-d by ring,reflected];exact mul_ne_zero (by positivity) P0
  have V:poch (1/2-J) d≠0:=by
    rw [show (1/2:ℚ)-J=1-b-d by unfold b parameter;ring,reflected]
    exact mul_ne_zero (by positivity) B0
  let C:=poch (1/2) d*poch b d
  have E:(∑r∈range (d+1),term A J d r)=C*
      ∑r∈range (d+1),(-1:ℚ)^r*(d.choose r:ℚ)*
        B (A-1/2) (1-A-d) r 0*B (1/2-A-J) A r 0:=by
    rw [mul_sum]
    apply sum_congr rfl;intro r hr
    have R:r≤d:=by have:=mem_range.mp hr;omega
    have D1:poch (1/2-d) r≠0:=below_nonzero U R
    have D2:poch (1/2-J) r≠0:=below_nonzero V R
    have X:poch (1/2) (d-r)=(-1:ℚ)^r*poch (1/2) d/poch (1/2-d) r:=by
      apply (eq_div_iff D1).2
      have T:=complementary (1/2:ℚ) d r R
      rw [show 1-(1/2:ℚ)-d=1/2-d by ring] at T
      exact T
    have Y:poch b (d-r)=(-1:ℚ)^r*poch b d/poch (1/2-J) r:=by
      apply (eq_div_iff D2).2
      have T:=complementary b d r R
      rw [show 1-b-d=1/2-J by unfold b parameter;ring] at T
      exact T
    have Z:poch (1/2-A-J) r=(-1:ℚ)^r*poch (A+J+1/2-r) r:=by
      rw [show 1/2-A-J=1-(A+J+1/2-r)-r by ring,reflected]
    have S:(-1:ℚ)^r*(-1)^r=1:=by rw [←mul_pow];norm_num
    unfold term B C
    change (d.choose r:ℚ)*poch (1/2) (d-r)*poch b (d-r)*
        poch (A-1/2) r*poch (A+J+1/2-r) r=_
    simp only [poch,Nat.add_zero,mul_one]
    rw [show A-1/2+(1-A-d)=1/2-d by ring,show 1/2-A-J+A=1/2-J by ring,X,Y,Z]
    field_simp [D1,D2] <;> ring_nf
    -- After clearing finite nonzero beta denominators, both sides
    -- contain the same pair of reflected signs.
  rw [E,physical_ratio hA J d H]
  change (poch (1/2) d*poch b d)*
    (poch A d/poch (1/2) d*(poch (A+J-d) d/poch b d))=poch A d*poch (A+J-d) d
  field_simp [P0,B0] <;> ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKLowestWaveBalancedRadialSum
