import AdS4CFT3.MellinOddKKFourChannelChargeCertificate
import AdS4CFT3.MellinOddKKConnectedRadialClosure
import AdS4CFT3.MellinOddKKFirstRadialTransferTable
import Mathlib.LinearAlgebra.Matrix.Rank
/-!
# Genuine rank-four resolved primary response

The 4×4 array mixes q=0,1,2,3 with J=0,2,4,6. The last diagonal
entry is precisely the sixth-shell q=3,J=6 primary. A compensated
determinant, after removing the independent leading spin coefficient
and the factorial charge growth on each radial row, vanishes like
p⁻⁶. Nonetheless the original unscaled, physical matrix is invertible
at each certified regular charge. Rank refers to resolved labels,
not to individual primary eigenstates inside a degenerate multiplet.
-/
namespace AdS4CFT3.MellinOddKKFourChannelMatrix
open Filter
open scoped Topology
open MellinOddKKFourChannelChargeCertificate (triple difference reduced factored)
open MellinOddKKConnectedChargeData (chart)
open MellinOddKKSixthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
noncomputable section

def block (g:ℕ→ℕ→ℝ):Matrix (Fin 4) (Fin 4) ℝ:=fun i j=>g i.val j.val
theorem reduce_first_row (g:ℕ→ℕ→ℝ) (row:∀j,g 0 j=1):
    (block g).det=triple (fun q j=>g q j-g q 0) :=by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,block,triple,row] <;> ring

def kinematic (t:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=block (fun q j=>chart q j t)
theorem firstrow (t:ℝ) (j:ℕ):chart 0 j t=1 := by
  simp [chart,MellinOddKKConnectedChargeData.numerator,MellinOddKKConnectedChargeData.denominator,
    MellinMixedKKAngularMomentPrimitive.eval]
theorem normalized_det {t:ℝ} (z:0≤t): (kinematic t).det=t^6*reduced t :=by
  unfold kinematic;rw [reduce_first_row _ (firstrow t)]
  exact factored z
theorem normalized_positive {t:ℝ} (z:0<t) (hi:t<1): 0<(kinematic t).det := by
  unfold kinematic;rw [reduce_first_row _ (firstrow t)]
  exact MellinOddKKFourChannelChargeCertificate.strictly_positive z hi

def known (p:ℚ):Prop:=∀ q j,q≤3→j≤3→spectrum p q j=table p q j
def physical (p:ℚ):Matrix (Fin 4) (Fin 4) ℝ:=block (fun q j=>(spectrum p q j:ℝ))
def leftScale (p:ℚ) (q:Fin 4):ℝ:=(p:ℝ)⁻¹^q.val*(q.val.factorial:ℝ)
def rightScale (p:ℚ) (j:Fin 4):ℝ:=((spectrum p 0 j.val:ℝ))⁻¹
def calibrated (p:ℚ):Matrix (Fin 4) (Fin 4) ℝ:=
  Matrix.diagonal (leftScale p)*physical p*Matrix.diagonal (rightScale p)

theorem attach {p:ℚ} (hp:1<p) (obs:known p):calibrated p=kinematic (p:ℝ)⁻¹ :=by
  ext q l
  have q3:q.val≤3:=by have:=q.isLt;omega
  have l3:l.val≤3:=by have:=l.isLt;omega
  have Z:0<table p 0 l.val:=MellinOddKKFirstRadialTransferTable.threshold_positive hp (by omega)
  change ((Matrix.diagonal (leftScale p)*physical p*Matrix.diagonal (rightScale p)):Matrix (Fin 4) (Fin 4) ℝ) q l=chart q.val l.val _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,
    MellinOddKKConnectedRadialClosure.chart_matches (q:=q.val) (l:=l.val) (by omega) p hp]
  change leftScale p q*(spectrum p q.val l.val:ℝ)*rightScale p l=_
  unfold leftScale rightScale MellinOddKKConnectedRadialNormalization.raw
  rw [obs _ _ q3 l3,obs 0 _ (by decide) l3]
  by_cases A:q.val=0
  · rw [if_pos A,A]
    have z:(table p 0 l.val:ℝ)≠0:=by exact_mod_cast Z.ne'
    simp [z]
  · rw [if_neg A]
    push_cast;ring

theorem physical_rank {p:ℚ} (hp:1<p) (obs:known p): (physical p).rank=4 :=by
  have P:1<(p:ℝ):=by exact_mod_cast hp
  have z:0<(p:ℝ)⁻¹:=by positivity
  have u:(p:ℝ)⁻¹<1:=by rw [←one_div];exact (div_lt_one (by linarith)).2 P
  have N: (calibrated p).det≠0:=by rw [attach hp obs];exact (normalized_positive z u).ne'
  rw [calibrated,Matrix.det_mul,Matrix.det_mul] at N
  have d:(physical p).det≠0:=fun v=>N (by simp [v])
  have I:IsUnit (physical p):=(Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr d)
  simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit _ I

theorem compensated (obs:∀b,known (oddCharge b)):
    Tendsto (fun b=>(oddCharge b:ℝ)^6*(calibrated (oddCharge b)).det) atTop (𝓝 (256/124479355)) :=by
  have T:Tendsto (fun b:ℕ=>(oddCharge b:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp MellinOddKKConnectedRadialClosure.tower
  have E:=MellinOddKKFourChannelChargeCertificate.continuous_zero.tendsto.comp T
  rw [MellinOddKKFourChannelChargeCertificate.first_nonzero] at E
  apply E.congr' (.of_forall fun b=>?_)
  have B:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  have Y:0<(oddCharge b:ℝ):=by exact_mod_cast (lt_trans (by norm_num : (0:ℚ)<1) B)
  rw [attach B (obs b),normalized_det (inv_nonneg.mpr Y.le)]
  change reduced _=_
  field_simp [Y.ne']
#print axioms physical_rank
#print axioms compensated
end
end AdS4CFT3.MellinOddKKFourChannelMatrix
