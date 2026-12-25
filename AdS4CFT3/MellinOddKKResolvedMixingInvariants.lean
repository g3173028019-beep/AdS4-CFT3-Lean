import AdS4CFT3.MellinOddKKFourthUniversalPrimary
import AdS4CFT3.MellinOddKKOrderedPrimaries
import AdS4CFT3.MellinOddKKLargeChargePlaquette
import AdS4CFT3.MellinOddKKThirdRankLimit
/-!
# Invariants of a genuine real 22pp primary expansion

Take as input the stated tree Barnes/Mack block expansion with the
known normalized heads. No independent OPE answers, rationality,
matrix properties, determinant signs or large-charge scalings are
assumed. All conclusions below apply to the real weighted physical
output of that expansion, including a different such output at each
odd charge along the tower. Indices label radial depth and half-spin,
not individual states inside a degenerate operator multiplet.
-/
namespace AdS4CFT3.MellinOddKKResolvedMixingInvariants
open Filter Real
open scoped Topology
open MellinOddKKPhysicalBlockRecovery (Expansion recovery)
open MellinOddKKFourthUniversalPrimary (complete)
open MellinOddKKFourthTriangle (table)
open MellinOddKKThirdRankLimit (block realDet)
open MellinOddKKLargeChargePlaquette (square corr)
open MellinOddKKLargeChargeObservables (charge)
open MellinOddKKChargeValuation (oddCharge)
noncomputable section

theorem value {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g) {q l:ℕ} (d:q+l≤4):
    g q l=(table p q l:ℝ) := by rw [recovery hp H,complete hp q l d]

theorem weighted_positive {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g) {q l:ℕ} (d:q+l≤4):
    0<g q l := by rw [value hp H d];exact_mod_cast MellinOddKKOrderedPrimaries.positive hp d

theorem resolved_rectangle {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g) {a b i j:ℕ}
    (ab:a<b) (ij:i<j) (d:b+j≤4):g a j*g b i<g b j*g a i := by
  rw [value hp H (q:=a) (l:=j) (by omega),value hp H (q:=b) (l:=i) (by omega),
    value hp H d,value hp H (q:=a) (l:=i) (by omega)]
  exact_mod_cast MellinOddKKOrderedPrimaries.every_rectangle hp ab ij d

theorem regular (b:ℕ):1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]

theorem low_matrix (b:ℕ) {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge b) g):
    block g=block (fun i j=>(table (oddCharge b) i j:ℝ)) := by
  ext i j
  exact value (regular b) H (by have:=i.isLt;have:=j.isLt;omega)

theorem resolved_rank (b:ℕ) {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge b) g):(block g).rank=3 := by
  rw [low_matrix b H];exact MellinOddKKThirdRankLimit.rank_at_odd b

def invariant (g:ℕ→ℕ→ℝ):ℝ:=realDet g/(g 0 0*g 1 1*g 2 2)

theorem normalized_det (b:ℕ) {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge b) g):
    invariant g=(MellinOddKKThreeChannelDeterminant.discriminant (table (oddCharge b)):ℝ) := by
  have e:realDet g=realDet (fun i j=>(table (oddCharge b) i j:ℝ)):=congrArg Matrix.det (low_matrix b H)
  unfold invariant
  rw [e,MellinOddKKThirdRankLimit.block_det,value (regular b) H (q:=0) (l:=0) (by decide),
    value (regular b) H (q:=1) (l:=1) (by decide),value (regular b) H (q:=2) (l:=2) (by decide)]
  simp only [MellinOddKKThreeChannelDeterminant.discriminant,
    MellinOddKKThreeChannelDeterminant.diag,Rat.cast_div,Rat.cast_mul]

theorem signed_tower (b:ℕ) {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge b) g):
    (b≤14→0 < invariant g) ∧ (15≤b→b≤322→invariant g<0) ∧ (323≤b→0 < invariant g) := by
  rw [normalized_det b H]
  exact_mod_cast MellinOddKKChargeSignBands.physical_regions b

theorem mixed_square {q l:ℕ} (d:q+l≤2) {G:ℕ→ℕ→ℕ→ℝ} (H:∀b,Expansion (oddCharge b) (G b)):
    Tendsto (fun b=>charge b*(square (G b) q l-1)) atTop (𝓝 (corr l)) := by
  apply (MellinOddKKLargeChargePlaquette.measured_correlation d).congr'
  filter_upwards with b
  unfold MellinOddKKLargeChargePlaquette.ratio square;dsimp only
  rw [value (regular b) (H b) (q:=q+1) (l:=l+1) (by omega),value (regular b) (H b) (q:=q) (l:=l) (by omega),
    value (regular b) (H b) (q:=q+1) (l:=l) (by omega),value (regular b) (H b) (q:=q) (l:=l+1) (by omega)]

theorem determinant_limit {G:ℕ→ℕ→ℕ→ℝ} (H:∀b,Expansion (oddCharge b) (G b)):
    Tendsto (fun b=>charge b^3*invariant (G b)) atTop (𝓝 (16/15015)) := by
  apply MellinOddKKThirdRankLimit.limit.congr'
  filter_upwards with b;rw [normalized_det b (H b)]

#print axioms resolved_rank
#print axioms signed_tower
#print axioms mixed_square
#print axioms determinant_limit
end
end AdS4CFT3.MellinOddKKResolvedMixingInvariants
