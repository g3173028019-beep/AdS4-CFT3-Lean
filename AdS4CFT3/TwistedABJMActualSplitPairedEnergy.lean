import AdS4CFT3.TwistedABJMActualSplitJointPairPotential
import AdS4CFT3.TwistedABJMActualEqualAnglePairedEnergy
/-! # Actual finite split paired Yang–Yang saddle energy

The logarithmic ratio is centered by d; the original physical CS angular
phase is d+δ, and the pair angle is (δ_i+δ_j)/2. Therefore the true
finite-rank saddle tension includes the split displacement in its linear
term, rather than reusing the equal-angle stationary equations.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set
variable {N:ℕ}
def actualPairedSplitLinear(k:ℕ)(d:ℝ)(δ:ActualPairedRealPoint N)(i:Fin N):ℝ:=
  (N:ℝ)-2*(i.val:ℝ)-1-(k:ℝ)*(d+δ i)/(2*Real.pi)

def actualSplitPairedEnergy(k:ℕ)(A B d:ℝ)(x δ:ActualPairedRealPoint N):ℝ:=
  (∑i:Fin N,∑j:Fin N,actualSplitJointPairPotential A B
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j))+
    ∑i:Fin N,actualPairedSplitLinear k d δ i*x i

def actualSplitPairedAllowed(N:ℕ)(A B:ℝ):Set (ActualPairedRealPoint N):=
  {δ|∀i,δ i∈actualSplitAllowedAngles A B}

theorem actual_split_paired_angle_allowed_avg(A B:ℝ)(δ:ActualPairedRealPoint N)(H:δ∈actualSplitPairedAllowed N A B)(i j:Fin N):
    actualPairedAngleAvg δ i j∈actualSplitAllowedAngles A B:=by
  have I:=H i
  have J:=H j
  change -B<(δ i+δ j)/2 ∧ (δ i+δ j)/2<A
  exact ⟨by linarith [I.1,J.1],by linarith [I.2,J.2]⟩

theorem actual_split_paired_allowed_convex(N:ℕ)(A B:ℝ):Convex ℝ (actualSplitPairedAllowed N A B):=by
  intro x X y Y a b ha hb hab i
  have E:= (convex_Ioo (-B) A) (X i) (Y i) ha hb hab
  simpa only [actualSplitAllowedAngles,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using E

theorem actual_paired_split_linear_combo(k:ℕ)(d:ℝ)(δ γ:ActualPairedRealPoint N)(a b:ℝ)(h:a+b=1)(i:Fin N):
    actualPairedSplitLinear k d (a • δ+b • γ) i=a*actualPairedSplitLinear k d δ i+b*actualPairedSplitLinear k d γ i:=by
  unfold actualPairedSplitLinear
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show b=1-a by linarith]
  ring

theorem actual_split_paired_energy_radial_convex(k:ℕ)(A B d:ℝ)(P:actualSplitNaturalParameters A B)(δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B):
    ConvexOn ℝ univ (fun x=>actualSplitPairedEnergy k A B d x δ):=by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have E(i j:Fin N):actualSplitJointPairPotential A B
      (actualPairedRadialDiff (a • x+b • y) i j) (actualPairedAngleAvg δ i j)≤
      a*actualSplitJointPairPotential A B (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)+
      b*actualSplitJointPairPotential A B (actualPairedRadialDiff y i j) (actualPairedAngleAvg δ i j):=by
    rw [actual_paired_radial_diff_combo]
    exact (actual_split_joint_pair_radial_convex A B P _ (actual_split_paired_angle_allowed_avg A B δ OK i j)).2
      (mem_univ (actualPairedRadialDiff x i j)) (mem_univ (actualPairedRadialDiff y i j)) ha hb hab
  have R(i:Fin N):actualPairedSplitLinear k d δ i*(a • x+b • y) i=
      a*(actualPairedSplitLinear k d δ i*x i)+b*(actualPairedSplitLinear k d δ i*y i):=by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  have L:=Finset.sum_le_sum (s:=univ) (fun i (_:i∈(univ:Finset (Fin N)))=>
    Finset.sum_le_sum (s:=univ) (fun j (_:j∈(univ:Finset (Fin N)))=>E i j))
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at L
  unfold actualSplitPairedEnergy
  simp_rw [R,Finset.sum_add_distrib,←Finset.mul_sum,smul_eq_mul,mul_add]
  linarith

theorem actual_split_paired_energy_angle_concave(k:ℕ)(A B d:ℝ)(P:actualSplitNaturalParameters A B)(x:ActualPairedRealPoint N):
    ConcaveOn ℝ (actualSplitPairedAllowed N A B) (actualSplitPairedEnergy k A B d x):=by
  refine ⟨actual_split_paired_allowed_convex N A B,?_⟩
  intro δ D γ G a b ha hb hab
  have Z:(0:ℝ)∈actualSplitAllowedAngles A B:=⟨neg_neg_of_pos P.2.2.1,P.1⟩
  have E(i j:Fin N):a*actualSplitJointPairPotential A B
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)+
      b*actualSplitJointPairPotential A B
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg γ i j)≤
      actualSplitJointPairPotential A B (actualPairedRadialDiff x i j)
        (actualPairedAngleAvg (a • δ+b • γ) i j):=by
    rw [actual_paired_angle_avg_combo]
    exact (actual_split_joint_pair_angle_concave A B P _ Z).2
      (actual_split_paired_angle_allowed_avg A B δ D i j) (actual_split_paired_angle_allowed_avg A B γ G i j) ha hb hab
  have R(i:Fin N):actualPairedSplitLinear k d (a • δ+b • γ) i*x i=
      a*(actualPairedSplitLinear k d δ i*x i)+b*(actualPairedSplitLinear k d γ i*x i):=by rw [actual_paired_split_linear_combo k d δ γ a b hab];ring
  have L:=Finset.sum_le_sum (s:=univ) (fun i (_:i∈(univ:Finset (Fin N)))=>
    Finset.sum_le_sum (s:=univ) (fun j (_:j∈(univ:Finset (Fin N)))=>E i j))
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at L
  unfold actualSplitPairedEnergy
  simp_rw [R,Finset.sum_add_distrib,←Finset.mul_sum,smul_eq_mul,mul_add]
  linarith

theorem actual_split_paired_energy_radial_continuous(k:ℕ)(A B d:ℝ)(P:actualSplitNaturalParameters A B)(δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B):
    Continuous (fun x=>actualSplitPairedEnergy k A B d x δ):=by
  have Pair(i j:Fin N):Continuous (fun x:ActualPairedRealPoint N=>actualSplitJointPairPotential A B
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)):=by
    have C:Continuous (fun t=>actualSplitJointPairPotential A B t (actualPairedAngleAvg δ i j)):=
      continuous_iff_continuousAt.mpr fun t=>(actual_split_joint_pair_radial_deriv A B P _ t
        (actual_split_paired_angle_allowed_avg A B δ OK i j)).continuousAt
    exact C.comp ((continuous_apply j).sub (continuous_apply i))
  have Q:Continuous (fun x:ActualPairedRealPoint N=>∑i:Fin N,actualPairedSplitLinear k d δ i*x i):=by
    exact continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_apply i))
  exact (continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>Pair i j))).add Q

theorem actual_split_paired_energy_angle_continuous(k:ℕ)(A B d:ℝ)(P:actualSplitNaturalParameters A B)(x:ActualPairedRealPoint N):
    ContinuousOn (actualSplitPairedEnergy k A B d x) (actualSplitPairedAllowed N A B):=by
  have Z:(0:ℝ)∈actualSplitAllowedAngles A B:=⟨neg_neg_of_pos P.2.2.1,P.1⟩
  have Pair(i j:Fin N):ContinuousOn (fun δ:ActualPairedRealPoint N=>actualSplitJointPairPotential A B
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)) (actualSplitPairedAllowed N A B):=by
    let f:=actualSplitJointPairPotential A B (actualPairedRadialDiff x i j)
    have C:ContinuousOn f (actualSplitAllowedAngles A B):=
      fun u U=>(actual_split_joint_pair_angle_deriv A B P _ u Z U).continuousAt.continuousWithinAt
    have D:Continuous (fun δ:ActualPairedRealPoint N=>actualPairedAngleAvg δ i j):=by unfold actualPairedAngleAvg;fun_prop
    exact C.comp D.continuousOn (fun δ OK=>actual_split_paired_angle_allowed_avg A B δ OK i j)
  have Q:Continuous (fun δ:ActualPairedRealPoint N=>∑i:Fin N,actualPairedSplitLinear k d δ i*x i):=by
    apply continuous_finsetSum
    intro i _
    unfold actualPairedSplitLinear
    fun_prop
  exact (continuousOn_finsetSum _ (fun i _=>continuousOn_finsetSum _ (fun j _=>Pair i j))).add Q.continuousOn

#print axioms actual_split_paired_energy_radial_convex
#print axioms actual_split_paired_energy_angle_concave
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
