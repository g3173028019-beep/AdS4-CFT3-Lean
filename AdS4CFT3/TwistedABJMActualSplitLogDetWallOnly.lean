import AdS4CFT3.TwistedABJMActualWeightedCSAllRowsInverse
import AdS4CFT3.TwistedABJMActualWeightedCSLogDetLower
import AdS4CFT3.TwistedABJMActualSplitWeightedAdmittance
import AdS4CFT3.TwistedABJMActualSplitPhysicalLogDetUpper
/-!
# The only potentially extensive selected determinant contribution
# isolated by these bounds is the actual summed self-wall logarithm.

Wall-only weights p_i=exp(-4|R_ii|) absorb the explicit actual
admittance of every physical row. The weighted inverse bound is
polynomial in N with no radial span or spacing assumption. Hence
the determinant lower budget is -16 Σ_i |R_ii| - O(N log N).
Together with its verified upper budget, the actual determinant
is subleading IF the physical summed self-wall force is subleading.
That extra assertion about the true selected sequence is not
claimed here (the physical tails may contribute extensively).
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Complex Finset
variable {N k:ℕ} {A B:ℝ}

theorem actual_weighted_bound_logdet_lower(k:ℕ)(g:Fin N→Fin N→ℂ)
    (p:Fin N→ℝ)(p0:∀i,0<p i)(L:ℝ)(L0:0<L)
    (JN:(edgeJacobian (k:ℂ) g).det≠0)
    (Inv:∀w:CoeffPoint N,‖pairedWeightedVector p w‖≤
      L*‖pairedWeightedVector (fun i=>(p i)⁻¹) ((edgeJacobian (k:ℂ) g).mulVec w)‖):
    4*(∑i:Fin N,Real.log (p i))-2*(N:ℝ)*Real.log L≤
      Real.log ‖(edgeJacobian (k:ℂ) g).det‖:=by
  let T:=pairedScaledJacobian k g p
  have WN:(pairedWeightDiagonal (fun i=>(p i)⁻¹)).det≠0:=paired_weight_det_nonzero p p0
  have TN:T.det≠0:=by
    unfold T pairedScaledJacobian
    rw [det_mul,det_mul]
    exact mul_ne_zero (mul_ne_zero WN JN) WN
  have TU:IsUnit T.det:=isUnit_iff_ne_zero.mpr TN
  have H(v:CoeffPoint N):‖T⁻¹.mulVec v‖≤L*‖v‖:=by
    let z:=T⁻¹.mulVec v
    have E:=Inv (pairedWeightedVector (fun i=>(p i)⁻¹) z)
    rw [paired_weight_inverse_cancel p p0,←paired_scaled_action] at E
    change _≤_*‖T.mulVec z‖ at E
    dsimp only [z] at E
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ TU,Matrix.one_mulVec] at E
    exact E
  have P:=matrix_sup_action_det_bound_sharp T⁻¹ L0.le H
  have I0:‖T⁻¹.det‖*‖T.det‖=1:=by
    rw [←norm_mul,Matrix.det_nonsing_inv_mul_det _ TU,norm_one]
  have I1:0<‖T⁻¹.det‖:=by
    by_contra H
    have E:‖T⁻¹.det‖=0:=le_antisymm (le_of_not_gt H) (norm_nonneg _)
    rw [E,zero_mul] at I0
    norm_num at I0
  have R:=Real.log_le_log I1 P
  have Z:=congrArg Real.log I0
  rw [Real.log_mul I1.ne' (norm_ne_zero_iff.mpr TN),Real.log_one] at Z
  have F:(Fintype.card (CoeffIndex N):ℝ)=2*(N:ℝ):=by simp [CoeffIndex];ring
  rw [Real.log_pow,F] at R
  have Lower: -2*(N:ℝ)*Real.log L≤Real.log ‖T.det‖:=by linarith
  dsimp [T,pairedScaledJacobian] at Lower
  rw [det_mul,det_mul,norm_mul,norm_mul,
    Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr WN) (norm_ne_zero_iff.mpr JN)) (norm_ne_zero_iff.mpr WN),
    Real.log_mul (norm_ne_zero_iff.mpr WN) (norm_ne_zero_iff.mpr JN),
    paired_weight_inverse_logdet p p0] at Lower
  linarith

theorem actual_split_paired_logdet_wall_only_lower(hk:0<k)(P:actualSplitNaturalParameters A B)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B):
    -(16*(∑i:Fin N,|actualSplitSelfForce A B δ i|)+2*(N:ℝ)*
      Real.log (1+2/(k:ℝ)^2+4*(N:ℝ)^2*actualSplitAdmittanceConstant A B/(k:ℝ)^2))≤
      Real.log ‖(edgeJacobian (k:ℂ) (actualSplitPairedSlope A B x δ)).det‖:=by
  let g:=actualSplitPairedSlope A B x δ
  let r(i:Fin N):ℝ:=|actualSplitSelfForce A B δ i|
  let p(i:Fin N):ℝ:=Real.exp (-4*r i)
  let C:=actualSplitAdmittanceConstant A B
  let M:ℝ:=(N:ℝ)*C
  let L:ℝ:=1+2/(k:ℝ)^2+4*(N:ℝ)*M/(k:ℝ)^2
  have C0:0<C:=div_pos (sq_pos_of_pos (actual_split_slope_decay_constant_pos A B P)) (actual_split_diss_floor_pos A B P)
  have M0:0≤M:=by positivity
  have L0:0<L:=by positivity
  have p0(i:Fin N):0<p i:=Real.exp_pos _
  have p1(i:Fin N):p i≤1:=by
    change Real.exp (-4*r i)≤1
    rw [←Real.exp_zero]
    apply Real.exp_le_exp.mpr
    unfold r
    linarith [abs_nonneg (actualSplitSelfForce A B δ i)]
  have D(i j:Fin N):0< -(g i j).im:=actual_split_paired_slope_dissipates A B P x δ OK i j
  have Row(i:Fin N):(∑j:Fin N,‖g i j‖^2/(-(g i j).im))≤M/(p i)^2:=by
    calc
      _≤∑j:Fin N,C*Real.exp (8*r i)*Real.exp (-|x j-x i|):=
        sum_le_sum fun j _=>actual_split_paired_admittance_row A B P x δ OK i j
      _≤∑_:Fin N,C*Real.exp (8*r i):=by
        apply sum_le_sum
        intro j _
        have H:Real.exp (-|x j-x i|)≤1:=by
          rw [←Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith [abs_nonneg (x j-x i)])
        simpa using mul_le_mul_of_nonneg_left H (show 0≤C*Real.exp (8*r i) by positivity)
      _=(N:ℝ)*C*Real.exp (8*r i):=by simp [nsmul_eq_mul,mul_assoc]
      _=_:=by
        change M*Real.exp (8*r i)=M/(p i)^2
        unfold p
        rw [pow_two,←Real.exp_add,show -4*r i+ -4*r i= -(8*r i) by ring,Real.exp_neg,div_inv_eq_mul]
  have Col(i:Fin N):(∑j:Fin N,‖g j i‖^2/(-(g j i).im))≤M/(p i)^2:=by
    have E:(∑j:Fin N,‖g j i‖^2/(-(g j i).im))=
        ∑j:Fin N,‖g i j‖^2/(-(g i j).im):=by
      apply sum_congr rfl
      intro j _
      change ‖actualSplitPairedSlope A B x δ j i‖^2/(-(actualSplitPairedSlope A B x δ j i).im)=_
      rw [actual_split_paired_slope_anti A B x δ i j,norm_neg]
      simp [g]
    rw [E]
    exact Row i
  have JN:(edgeJacobian (k:ℂ) g).det≠0:=by
    intro E
    obtain ⟨w,W,K⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr E
    exact W (actual_strict_edge_action_kernel hk g w D K)
  have Inv:=actual_all_rows_weighted_inverse_bound hk g p p0 p1 D M M0 Row Col
  have H:=actual_weighted_bound_logdet_lower k g p p0 L L0 JN Inv
  have Log(i:Fin N):Real.log (p i)= -(4*r i):=by unfold p;rw [Real.log_exp];ring
  simp_rw [Log,Finset.sum_neg_distrib,←Finset.mul_sum] at H
  change -(16*(∑i:Fin N,r i)+2*(N:ℝ)*Real.log (1+2/(k:ℝ)^2+4*(N:ℝ)^2*C/(k:ℝ)^2))≤_
  have E:L=1+2/(k:ℝ)^2+4*(N:ℝ)^2*C/(k:ℝ)^2:=by unfold L M;ring
  rw [←E]
  linarith only [H]

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_split_paired_logdet_wall_only_lower
