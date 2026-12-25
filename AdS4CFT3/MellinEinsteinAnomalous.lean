import AdS4CFT3.MellinEinsteinProjection
import AdS4CFT3.MellinEinsteinTree
import AdS4CFT3.MellinEinsteinNormalization
/-! # The pure Einstein one-loop twist-two spectrum in k=2 ABJM
Physical interfaces: the ACR crossed [0040] z³log z discontinuity, CH
pole matching, and the tree OPE derivative relation δa=∂τ(a γ_R).
The inversion, spin/twist derivatives of the tree data, ordinary and
superblock normalizations, and all reported numbers are derived. -/
namespace AdS4CFT3.MellinEinsteinAnomalous
open Real MeasureTheory MellinEinsteinNormalization
open MellinEinsteinTree (g z rational path)
open MellinEinsteinGFFT (diag logSlope)
open MellinEinsteinProjection (normalized factor aa bb)
open MellinTwistFourOPE (a2)
noncomputable section
def tree (j:ℕ):ℝ:=path j 0/π^2
def ordinary (j:ℕ):ℝ:=deriv (lnOrd j) 0/2
def superBlock (j:ℕ):ℝ:=deriv (sf j) 0/(2*sf j 0)
def shift (j:ℕ):ℝ:=normalized j+tree j*(deriv (path j) 0/π^2)+
    (tree j)^2*(deriv (diag j) 0/(2*(a2 j:ℝ))+ordinary j+superBlock j)
theorem sf_pos (j:ℕ):0<sf j 0:=by
  unfold sf f;simp only [sub_zero,add_zero,add_sub_cancel_left,add_sub_cancel_right];positivity
theorem block_corrections (j:ℕ):ordinary j=(alt j:ℝ) ∧ superBlock j= -7/12:=by
  unfold ordinary superBlock;rw [(ord j).deriv,(true_sf j).deriv];constructor <;>field_simp [(sf_pos j).ne'] <;>ring
/-- The unsimplified double pole: aJ,aT,gJ,gT are independent first
derivatives with respect to spin and twist. No equality of spin and twist
derivatives is assumed. Their two measured *directional* combinations
are precisely what survives after the physical tree OPE subtraction. -/
theorem pole_match (j:ℕ)(γ aJ aT gJ gT δa:ℝ)
    (aJet:aJ-2*aT=deriv (diag j) 0)
    (gJet:gJ-gT=deriv (path j) 0/π^2)
    (ope:δa=aT*tree j+(a2 j:ℝ)*gT)
    (pole:γ=normalized j+((aJ*(tree j)^2+2*(a2 j:ℝ)*tree j*gJ)/2-δa*tree j)/(a2 j:ℝ)+
      (ordinary j+superBlock j)*(tree j)^2):γ=shift j:=by
  rw [pole,ope,shift,←aJet,←gJet];field_simp [(MellinLongLoop.a2_pos j).ne'] <;>ring
def A (j:ℕ):ℚ:=factor j*aa (j+2)-64*g j*rational j+(g j)^2*(logSlope j+alt j-7/12)
def B (j:ℕ):ℚ:=factor j*bb (j+2)+(64/6)*g j*z j
theorem all_spins (j:ℕ)(hj:2≤j):shift j=(A j:ℝ)/π^4+(B j:ℝ)/π^2:=by
  unfold shift tree;rw [MellinEinsteinProjection.measured j hj,MellinEinsteinTree.base,
    (MellinEinsteinTree.measured j).deriv,(MellinEinsteinGFFT.slope j).deriv,
    (block_corrections j).1,(block_corrections j).2]
  unfold A B;push_cast;field_simp [Real.pi_ne_zero,(MellinLongLoop.a2_pos j).ne'] <;>ring
set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
theorem examples:A 2=1645242368/1125 ∧ B 2= -207785984/663 ∧
    A 4=80952501344/25725 ∧ B 4= -2170015744/6783 ∧
    A 6=390813996864224/99324225 ∧ B 6= -45500125184/115115 ∧
    A 8=76216910580802304/16082705925 ∧ B 8= -6191184326656/12978225 ∧
    A 10=48653596210861256960/8747189171721 ∧ B 10= -1140446924800/2032639:=by decide +kernel
#print axioms pole_match
#print axioms all_spins
#print axioms examples
end
end AdS4CFT3.MellinEinsteinAnomalous
