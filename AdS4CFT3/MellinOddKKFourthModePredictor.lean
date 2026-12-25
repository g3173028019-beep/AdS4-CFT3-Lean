import AdS4CFT3.MellinOddKKFifthCompleteMatch
import AdS4CFT3.MellinOddKKThirdRankLimit
/-!
# What rank-three radial/spin mixing would force at the sixth diagonal

The first fifteen entries of the 4×4 rectangle are fixed at every
physical odd charge by the complete fifth primary diagonal. The sole
unseen entry is q=3,J=6. Since the preceding 3×3 determinant was
proved nonzero on the whole odd tower, rank ≤3 would force a unique
numerical value for that missing primary. This constructs the
all-charge falsification test without presuming a sixth-order formula.
-/
namespace AdS4CFT3.MellinOddKKFourthModePredictor
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKFifthTriangle (table)
open MellinOddKKPhysicalBlockRecovery (Expansion)
noncomputable section
variable {K:Type*} [CommRing K]

def tri (g:ℕ→ℕ→K) (a b c:ℕ):K:=
  g 0 a*(g 1 b*g 2 c-g 1 c*g 2 b)-g 0 b*(g 1 a*g 2 c-g 1 c*g 2 a)+
    g 0 c*(g 1 a*g 2 b-g 1 b*g 2 a)

def lower (g:ℕ→ℕ→K):K:=g 3 0*tri g 1 2 3-g 3 1*tri g 0 2 3+g 3 2*tri g 0 1 3
def quad (g:ℕ→ℕ→K):K:=g 3 3*tri g 0 1 2-lower g
def matrix (g:ℕ→ℕ→K):Matrix (Fin 4) (Fin 4) K:=fun i j=>g i.val j.val

theorem determinant (g:ℕ→ℕ→K):(matrix g).det=quad g :=by
  rw [Matrix.det_succ_row (matrix g) 3]
  simp only [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,matrix,
    Nat.reduceAdd,Nat.reducePow,Fin.val_succ,Fin.val_zero,Fin.isValue]
  change _=quad g
  norm_num [Fin.succAbove,quad,lower,tri] <;> ring

def expected (b:ℕ):ℚ:=lower (table (oddCharge b))/tri (table (oddCharge b)) 0 1 2

theorem pivot (b:ℕ):tri (table (oddCharge b)) 0 1 2≠0:=by
  have e:tri (table (oddCharge b)) 0 1 2=
     MellinOddKKThreeChannelDeterminant.det (MellinOddKKFourthTriangle.table (oddCharge b)):=rfl
  rw [e];exact MellinOddKKChargeSignBands.nonsingular b

theorem actual {b:ℕ} {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge b) g):
    (matrix g).det=((tri (table (oddCharge b)) 0 1 2:ℚ):ℝ)*(g 3 3-(expected b:ℝ)) :=by
  have E:=fun {i j:ℕ} (d:i+j≤5)=>MellinOddKKFifthCompleteMatch.expanded (MellinOddKKResolvedMixingInvariants.regular b) H d
  have A:tri g 0 1 2=((tri (table (oddCharge b)) 0 1 2:ℚ):ℝ):=by
    unfold tri;push_cast;simp only [E (by decide : 0+0≤5),E (by decide : 0+1≤5),E (by decide : 0+2≤5),
      E (by decide : 1+0≤5),E (by decide : 1+1≤5),E (by decide : 1+2≤5),E (by decide : 2+0≤5),
      E (by decide : 2+1≤5),E (by decide : 2+2≤5)]
  have B:lower g=((lower (table (oddCharge b)):ℚ):ℝ):=by
    unfold lower tri;push_cast
    simp only [E (by decide : 0+0≤5),E (by decide : 0+1≤5),E (by decide : 0+2≤5),E (by decide : 0+3≤5),
      E (by decide : 1+0≤5),E (by decide : 1+1≤5),E (by decide : 1+2≤5),E (by decide : 1+3≤5),
      E (by decide : 2+0≤5),E (by decide : 2+1≤5),E (by decide : 2+2≤5),E (by decide : 2+3≤5),
      E (by decide : 3+0≤5),E (by decide : 3+1≤5),E (by decide : 3+2≤5)]
  rw [determinant,quad,A,B];unfold expected
  push_cast
  field_simp [show ((tri (table (oddCharge b)) 0 1 2:ℚ):ℝ)≠0 by exact_mod_cast pivot b,sub_eq_zero] <;> ring

theorem determinant_zero_iff {b:ℕ} {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge b) g):
    (matrix g).det=0 ↔ g 3 3=(expected b:ℝ) :=by
  rw [actual H,mul_eq_zero];simp [show ((tri (table (oddCharge b)) 0 1 2:ℚ):ℝ)≠0 by exact_mod_cast pivot b,sub_eq_zero]

/-- A separable three-channel ansatz is a matrix product; no use is
made of its factors being positive, or of their origin. -/
theorem rejects {b:ℕ} {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge b) g) (miss:g 3 3≠(expected b:ℝ)):
    (matrix g).rank=4 ∧ ¬∃(a:Matrix (Fin 4) (Fin 3) ℝ) (c:Matrix (Fin 3) (Fin 4) ℝ),matrix g=a*c :=by
  have nz:(matrix g).det≠0:=mt (determinant_zero_iff H).1 miss
  have U:IsUnit (matrix g):=(Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr nz)
  have rank:(matrix g).rank=4:=by simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit (matrix g) U
  refine ⟨rank,?_⟩
  rintro ⟨a,c,E⟩
  have B:= (Matrix.rank_mul_le_left a c).trans a.rank_le_card_width
  rw [←E,rank] at B
  norm_num at B

#print axioms actual
#print axioms rejects
end
end AdS4CFT3.MellinOddKKFourthModePredictor
