import AdS4CFT3.D4FluxActualRaritaProjectionHermitian

/-! # Actual norm of a real-vector Clifford multiplication

A real ambient vector contracts the same finite Fock
Clifford matrices used in the physical polynomial
spinor and vector-spinor modes. Hermiticity of each
actual generator and the mixed anticommutator yield
the exact squared norm factor ∑ a_i². In particular
normal multiplication on the actual real unit sphere
is an isometry between the two physical chiralities.

This is the finite pointwise input for the true all-degree
scalar×constant-spinor angular Dirac-gradient norm. It
does not assert the same norm formula for arbitrary
complex vectors; for them the antisymmetric Clifford
cross terms need not cancel.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFockRealCliffordCombination
open D4FluxActualRaritaProjectionHermitian (spinPair spin_smul_left spin_sum_left chiral_adjoint)
open D4FluxEightCliffordChiralRealization (S Ket gamma)
open D4FluxChiralRaritaTwoFormRank (Axis)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

def comboP (c:Bool) (a:Axis→ℝ) (u:S):S:=∑i:Axis,(a i:ℂ) • (gamma (!c)).p i u
def comboM (c:Bool) (a:Axis→ℝ) (u:S):S:=∑i:Axis,(a i:ℂ) • (gamma (!c)).m i u
def normSquared (a:Axis→ℝ):ℂ:=∑i:Axis,((a i:ℝ):ℂ)^2

theorem spin_sum_right {I:Type*} [Fintype I] (u:S) (v:I→S):
    spinPair u (∑i,v i)=∑i,spinPair u (v i):=by
  unfold spinPair
  simp only [Finset.sum_apply,inner_sum]
  exact Finset.sum_comm
theorem spin_smul_right (a:ℂ) (u v:S):spinPair u (a • v)=a*spinPair u v:=by
  simp only [spinPair,Pi.smul_apply,inner_smul_right,Finset.mul_sum]

theorem real_combo_adjoint (c:Bool) (a:Axis→ℝ) (u v:S):
    spinPair (comboP c a u) v=spinPair u (comboM c a v):=by
  unfold comboP comboM
  simp only [spin_sum_left,spin_sum_right,spin_smul_left,spin_smul_right,chiral_adjoint]
  simp

theorem opposite_mixed (c:Bool) (i j:Axis) (u:S):
    (gamma (!c)).m i ((gamma (!c)).p j u)+
      (gamma (!c)).m j ((gamma (!c)).p i u)=if i=j then (2:ℂ) • u else 0:=by
  have E:=(gamma c).mixed i j u
  cases c <;>exact E

theorem combo_square (c:Bool) (a:Axis→ℝ) (u:S):
    comboM c a (comboP c a u)=normSquared a • u:=by
  have E:comboM c a (comboP c a u)=
      ∑i:Axis,∑j:Axis,((a i:ℂ)*(a j:ℂ)) • ((gamma (!c)).m i ((gamma (!c)).p j u)):=by
    simp only [comboM,comboP,map_sum,map_smul,Finset.smul_sum,smul_smul]
  have F:comboM c a (comboP c a u)=
      ∑i:Axis,∑j:Axis,((a i:ℂ)*(a j:ℂ)) • ((gamma (!c)).m j ((gamma (!c)).p i u)):=by
    rw [E,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  have H:comboM c a (comboP c a u)+comboM c a (comboP c a u)=
      (2:ℂ) • (normSquared a • u):=by
    conv_lhs=>lhs;rw [E]
    conv_lhs=>rhs;rw [F]
    simp only [←Finset.sum_add_distrib,←smul_add,opposite_mixed,normSquared,Finset.sum_smul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl,pow_two]
      module
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have Z:(2:ℂ) • (comboM c a (comboP c a u)-normSquared a • u)=0:=by
    rw [smul_sub,two_smul,H,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp Z).resolve_left (by norm_num))

theorem real_combo_P_norm (c:Bool) (a:Axis→ℝ) (u:S):
    spinPair (comboP c a u) (comboP c a u)=normSquared a*spinPair u u:=by
  rw [real_combo_adjoint,combo_square,spin_smul_right]

theorem opposite_combo (c:Bool) (a:Axis→ℝ) (u:S):comboM c a u=comboP (!c) a u:=by
  cases c <;>rfl

theorem real_combo_M_norm (c:Bool) (a:Axis→ℝ) (u:S):
    spinPair (comboM c a u) (comboM c a u)=normSquared a*spinPair u u:=by
  rw [opposite_combo,real_combo_P_norm]

theorem real_unit_norm (a:Axis→ℝ) (h:∑i,a i^2=1):normSquared a=1:=by
  unfold normSquared
  exact_mod_cast h

theorem real_normal_isometry (c:Bool) (a:Axis→ℝ) (h:∑i,a i^2=1) (u:S):
    spinPair (comboM c a u) (comboM c a u)=spinPair u u:=by
  rw [real_combo_M_norm,real_unit_norm a h,one_mul]

end D4FluxActualFockRealCliffordCombination
#print axioms AdS4CFT3.D4FluxActualFockRealCliffordCombination.real_combo_P_norm
