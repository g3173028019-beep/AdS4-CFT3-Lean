import AdS4CFT3.MellinOddGravityFirstMack
/-! # Actual spin-four Mack quadrupole and scalar traces
The two spin-four residues needed in the second excited primary
are expanded directly from the CGP four-index formula. -/
namespace AdS4CFT3.MellinOddGravitySecondMack
open Finset
open MellinEvenKKMack (indices)
open MellinEvenKKMackQ (value aQ fQ wQ waveQ r)
open MellinOddGravityFirstMack (ids₁ ids₂)
noncomputable section
theorem i₀:indices 4 0={![0,0,0,4],![0,0,1,3],![0,0,2,2],![0,0,3,1],![0,0,4,0],![0,1,0,3],![0,1,1,2],![0,1,2,1],![0,1,3,0],![0,2,0,2],![0,2,1,1],![0,2,2,0],![0,3,0,1],![0,3,1,0],![0,4,0,0],![1,0,0,3],![1,0,1,2],![1,0,2,1],![1,0,3,0],![1,1,0,2],![1,1,1,1],![1,1,2,0],![1,2,0,1],![1,2,1,0],![1,3,0,0],![2,0,0,2],![2,0,1,1],![2,0,2,0],![2,1,0,1],![2,1,1,0],![2,2,0,0],![3,0,0,1],![3,0,1,0],![3,1,0,0],![4,0,0,0]}:=by decide +kernel
theorem i₁:indices 4 1={![0,0,0,2],![0,0,1,1],![0,0,2,0],![0,1,0,1],![0,1,1,0],![0,2,0,0],![1,0,0,1],![1,0,1,0],![1,1,0,0],![2,0,0,0]}:=by decide +kernel
theorem i₂:indices 4 2={![0,0,0,0]}:=by decide +kernel
def P20 (a v:ℚ):ℚ:=4*v^2+a^2/(2*a+1)
def P22 (a v:ℚ):ℚ:=4*v^2-(a+1)*(5*a^2+3*a+1)/(3*a*(2*a+1))
def P41 (a v:ℚ):ℚ:=16*v^4+8*v^2*(9*a^2+26*a+11)/(7*(2*a+5))-
  3*(a+1)^2*(a+3)^2/(7*(2*a+3)*(2*a+5))
def P42 (a v:ℚ):ℚ:=16*v^4-8*v^2*(a+3)*(3*a^2+7*a+1)/(7*a*(2*a+5))-
  3*(a+2)^2*(13*a^3+32*a^2+16*a+6)/(35*a*(2*a+3)*(2*a+5))
set_option maxHeartbeats 5000000
macro "small_mack" : tactic =>`(tactic|
  (simp (disch:=decide) only [value,show 2/2+1=2 by decide,show 4/2+1=3 by decide,
     Finset.sum_range_succ,Finset.sum_range_zero,ids₂,ids₁,i₀,i₁,i₂,Finset.sum_insert,Finset.sum_singleton]
   norm_num [aQ,fQ,wQ,waveQ,r,P20,P22,P41,P42,Nat.factorial]
   field_simp (disch:=first | positivity | linarith | (apply mul_ne_zero <;> first | positivity | linarith) | nlinarith) <;>ring
   all_goals field_simp (disch:=first | positivity | linarith | nlinarith) <;>ring))
theorem lo₂ {a:ℚ}(ha:2<a)(v:ℚ):value (3/2) (3/2-(2*a+2)) (2*a) v 2=P20 a v:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ a=t+2:=⟨a-2,by linarith,by ring⟩
  small_mack
theorem hi₂ {a:ℚ}(ha:2<a)(v:ℚ):value (3/2) (3/2-(2*a+2)) (2*(a+2)) v 2=P22 a v:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ a=t+2:=⟨a-2,by linarith,by ring⟩
  small_mack
theorem lo₄ {a:ℚ}(ha:2<a)(v:ℚ):value (3/2) (3/2-(2*a+4)) (2*(a+1)) v 4=P41 a v:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ a=t+2:=⟨a-2,by linarith,by ring⟩
  small_mack
theorem hi₄ {a:ℚ}(ha:2<a)(v:ℚ):value (3/2) (3/2-(2*a+4)) (2*(a+2)) v 4=P42 a v:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ a=t+2:=⟨a-2,by linarith,by ring⟩
  small_mack
#print axioms hi₄
end
end AdS4CFT3.MellinOddGravitySecondMack
