import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSeriesBounds
/-!
# True uniform horizon series continuity in K,c,s
To locate small physical momentum quasinormal roots, a
single-frequency continuation is not enough. The genuine
Frobenius coefficients also depend continuously on K,c,s.
On a common cap R̄ for the growth rate, a fixed radius
1/(8R̄) has the same geometric majorant for each solution.
This is the joint parameter input for the actual small-K
source expansion on complex-frequency contours.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

abbrev FrobParameter:=ℝ × ℝ × ℂ

def frobJointDomain (a cap:ℝ):Set FrobParameter:=
  {p|p.2.2∈frobDisk a∧frobGrowth a p.1 p.2.1≤cap}

lemma frobGrowth_continuous (a:ℝ):Continuous (fun p:ℝ×ℝ=>frobGrowth a p.1 p.2):=by
  unfold frobGrowth frobQ₁ frobQ₂ frobQ₃ hotV₀ hotV₁ hotV₂
  fun_prop

lemma frobA_joint_continuous (a:ℝ) (n:ℕ):
    Continuous (fun p:FrobParameter=>frobA a p.1 p.2.1 n):=by
  unfold frobA hotV₀
  fun_prop
lemma frobB_joint_continuous (a:ℝ) (n:ℕ):
    Continuous (fun p:FrobParameter=>frobB a p.2.1 n):=by
  unfold frobB hotV₁
  fun_prop
lemma frobDen_joint_continuous (a:ℝ) (n:ℕ):
    Continuous (fun p:FrobParameter=>frobDen a p.2.2 n):=by
  unfold frobDen
  fun_prop

theorem frob_state_joint_continuous {a cap:ℝ} (hot:a<3) (H:ℂ):
    ∀n:ℕ,
      ContinuousOn (fun p:FrobParameter=>(frobState a p.1 p.2.1 p.2.2 H n).1) (frobJointDomain a cap)∧
      ContinuousOn (fun p:FrobParameter=>(frobState a p.1 p.2.1 p.2.2 H n).2.1) (frobJointDomain a cap)∧
      ContinuousOn (fun p:FrobParameter=>(frobState a p.1 p.2.1 p.2.2 H n).2.2) (frobJointDomain a cap):=by
  intro n
  induction n with
  |zero=>
    exact ⟨continuousOn_const,continuousOn_const,continuousOn_const⟩
  |succ n ih=>
    obtain ⟨A,B,C⟩:=ih
    have D:∀p∈frobJointDomain a cap,frobDen a p.2.2 (n+1)≠0:=fun p P=>
      frobDen_ne_zero hot P.1 (Nat.succ_pos n)
    have T:=(( (frobA_joint_continuous a (n+1)).continuousOn.mul A).add
      ((frobB_joint_continuous a (n+1)).continuousOn.mul B)).add (C.const_mul (frobC a (n+1)))
    exact ⟨T.div (frobDen_joint_continuous a (n+1)).continuousOn D,A,B⟩

theorem frob_coeff_joint_continuous {a cap:ℝ} (hot:a<3) (H:ℂ) (n:ℕ):
    ContinuousOn (fun p:FrobParameter=>frobCoeff a p.1 p.2.1 p.2.2 H n) (frobJointDomain a cap):=
  (frob_state_joint_continuous hot H n).1

def frobJointRadius (cap:ℝ):ℝ:=1/(8*cap)
def frobJointFieldDomain (a cap:ℝ):Set (FrobParameter × ℂ):=
  frobJointDomain a cap ×ˢ {x|‖x‖≤frobJointRadius cap}

lemma frobJointRadius_le {a cap:ℝ} (hot:a<3) {p:FrobParameter} (P:p∈frobJointDomain a cap):
    frobJointRadius cap≤frobRadius a p.1 p.2.1:=by
  have G:=frobGrowth_pos hot p.1 p.2.1
  have C:0<cap:=G.trans_le P.2
  unfold frobJointRadius frobRadius
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left P.2 (by norm_num))

theorem frob_joint_term_bound {a cap:ℝ} (hot:a<3) (H:ℂ) {p:FrobParameter} {x:ℂ}
    (P:p∈frobJointDomain a cap) (X:‖x‖≤frobJointRadius cap) (n:ℕ):
    ‖frobTerm a p.1 p.2.1 p.2.2 H x n‖≤2*‖H‖*(1/2:ℝ)^n:=by
  have B:=frob_term_bound hot P.1 (X.trans (frobJointRadius_le hot P)) n (H:=H)
  simpa only [frobSeriesMajorant,pow_zero,mul_one] using B

theorem frob_joint_first_term_bound {a cap:ℝ} (hot:a<3) (H:ℂ) {p:FrobParameter} {x:ℂ}
    (P:p∈frobJointDomain a cap) (X:‖x‖≤frobJointRadius cap) (n:ℕ):
    ‖frobFirstTerm a p.1 p.2.1 p.2.2 H x n‖≤2*‖H‖*cap*(1/2:ℝ)^n:=by
  have B:=frob_first_term_bound hot P.1 (X.trans (frobJointRadius_le hot P)) n (H:=H)
  unfold frobSeriesMajorant at B
  rw [pow_one] at B
  apply B.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P.2 (by positivity)) (by positivity)

theorem frob_joint_second_term_bound {a cap:ℝ} (hot:a<3) (H:ℂ) {p:FrobParameter} {x:ℂ}
    (P:p∈frobJointDomain a cap) (X:‖x‖≤frobJointRadius cap) (n:ℕ):
    ‖frobSecondTerm a p.1 p.2.1 p.2.2 H x n‖≤2*‖H‖*cap^2*(1/2:ℝ)^n:=by
  have B:=frob_second_term_bound hot P.1 (X.trans (frobJointRadius_le hot P)) n (H:=H)
  unfold frobSeriesMajorant at B
  apply B.trans
  have G:=frobGrowth_pos hot p.1 p.2.1
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ G.le P.2 _) (by positivity)) (by positivity)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
