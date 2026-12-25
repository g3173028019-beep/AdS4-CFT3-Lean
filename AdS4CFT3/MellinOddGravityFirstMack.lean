import AdS4CFT3.MellinOddGravityBlock
/-! # Actual first radial scalar and spin-two Mack descendants at odd threshold
The spin-two Mellin residue at its first radial pole is not constant.
It is 4 v² − (a+1)²/[3(2a+1)]. Integrating the complete polynomial, including its trace,
produces the universal first scalar descendant −4/3 relative to the spin-two head. -/
namespace AdS4CFT3.MellinOddGravityFirstMack
open Finset
open MellinOddGravityJetQ (R)
open MellinOddGravityMackIntegral (mesh node moment)
open MellinEvenKKMack (indices Idx)
open MellinEvenKKMackQ (value)
open MellinOddGravityBlock (A delta head block scale)
noncomputable section
theorem ids₀:indices 0 0={![0,0,0,0]}:=by decide +kernel
theorem ids₁:indices 2 1={![0,0,0,0]}:=by decide +kernel
theorem ids₂:indices 2 0={![0,0,0,2],![0,0,1,1],![0,0,2,0],![0,1,0,1],![0,1,1,0],![0,2,0,0],![1,0,0,1],![1,0,1,0],![1,1,0,0],![2,0,0,0]}:=by decide +kernel
theorem val₀ (h η τ v:ℚ):value h η τ v 0=1:=by
  norm_num [value,ids₀,Finset.sum_range_succ,MellinEvenKKMackQ.aQ,MellinEvenKKMackQ.fQ,
     MellinEvenKKMackQ.wQ,MellinEvenKKMackQ.waveQ,MellinEvenKKMackQ.r]
def quadratic (a v:ℚ):ℚ:=4*v^2-(a+1)^2/(3*(2*a+1))
set_option maxHeartbeats 1400000 in
theorem val₂ {a:ℚ}(h:1<a)(v:ℚ):value (3/2) (3/2-(2*a+2)) (2*(a+1)) v 2=quadratic a v:=by
  simp (disch:=decide) only [value,show 2/2+1=2 by decide,Finset.sum_range_succ,Finset.sum_range_zero,
    ids₂,ids₁,Finset.sum_insert,Finset.sum_singleton]
  norm_num [MellinEvenKKMackQ.aQ,MellinEvenKKMackQ.fQ,MellinEvenKKMackQ.wQ,MellinEvenKKMackQ.waveQ,
    MellinEvenKKMackQ.r,quadratic,Nat.factorial]
  ring_nf
  all_goals field_simp (disch:=first | positivity | nlinarith [sq_nonneg a]) <;>ring
def pref₀ (a:ℚ):ℚ:=a^4/((2*a-1/2)*(2*a)*(2*a+1))
theorem flat₀ {a:ℚ}(ha:0<a):mesh a (node a (3/2) (3/2-2*a) (2*a) 0) 0 0=1:=by
  norm_num [mesh,node,val₀,moment,MellinEvenKKNewton.newton,Finset.sum_range_succ,R]
theorem flat₂ {a:ℚ}(ha:1<a):mesh (a+1) (node (a+1) (3/2) (3/2-(2*a+2)) (2*(a+1)) 2) 2 0=
    -2*(a+1)^2*(4*a+3)/(3*(2*a+1)*(2*a+3)):=by
  unfold mesh node
  simp only [val₂ ha]
  norm_num [MellinEvenKKNewton.newton,Finset.sum_range_succ,moment,R,Nat.choose,Nat.factorial,quadratic]
  field_simp (disch:=first | positivity | linarith) <;>ring
theorem spin₀ (b:ℕ):block b 0 0 1 0=head b 0 0*pref₀ (A b 0):=by
  have q:1<A b 0:=by unfold A MellinOddGravityBlock.T;push_cast;linarith [Nat.cast_nonneg (α:=ℚ) b]
  have d:(delta b 0 0:ℚ)=2*A b 0:=by unfold delta A;push_cast;ring
  unfold block scale;dsimp only;rw [d]
  norm_num [mesh,node,val₀,moment,MellinEvenKKNewton.newton,Finset.sum_range_succ,R,MellinEvenKKR4Sum.f,pref₀]
  ring
theorem spin₂ (b:ℕ):block b 0 2 1 0= -(4/3)*head b 0 2:=by
  have q:1<A b 0:=by unfold A MellinOddGravityBlock.T;push_cast;linarith [Nat.cast_nonneg (α:=ℚ) b]
  have d:(delta b 0 2:ℚ)=2*A b 0+2:=by unfold delta A;push_cast;ring
  unfold block scale;dsimp only;rw [d];simp only [Nat.cast_one,Nat.cast_ofNat]
  rw [flat₂ q]
  norm_num [R,MellinEvenKKR4Sum.f]
  field_simp (disch:=first | positivity | linarith) <;>ring
theorem primary_scalar (b n:ℕ):block b 0 0 0 n=head b 0 0*
    (R n (A b 0)^2/(R n (2*A b 0)*(n.factorial:ℚ))):=by
  unfold block scale mesh;dsimp only
  norm_num [Finset.sum_range_succ,MellinEvenKKNewton.newton,node,val₀,moment,R,MellinEvenKKR4Sum.f]
  ring <;>simp
#print axioms spin₂
end
end AdS4CFT3.MellinOddGravityFirstMack
