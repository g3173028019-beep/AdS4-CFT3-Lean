import AdS4CFT3.TwistedGeneralLevelWeakLaw
import AdS4CFT3.TwistedVacuumAngularGap
/-! Microscopic angular defect budget of the actual positive-level vacuum. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
theorem level_defect_sum {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(p:Fin N→ℝ):
    (∑i,∑j,pairDef w p i j)=2*(levelYang K (rpart w) (apart w)-levelYang K (rpart w) p):=by
  let r:=rpart w;let a:=apart w;let d:=fun i=>p i-a i
  let g:=fun i j=>A (orderedGap r i j) (a i+a j)
  have sym(i j):g i j=g j i:=by dsimp [g];rw [gap_symm,add_comm]
  have G(i j):g i j=A (r i-r j) (a i+a j):=by unfold g orderedGap;split_ifs;rfl;rw [←neg_sub (r i) (r j),A_even]
  have row(i): (∑j,g i j)=(K:ℝ)*r i:=by
    simp_rw [G]
    have E:=real_eq S i
    change r i=(K:ℝ)⁻¹*(∑j,A (r i-r j) (a i+a j)) at E
    have kn:(K:ℝ)≠0:=by exact_mod_cast kp.ne'
    rw [←mul_comm,←div_eq_mul_inv] at E
    simpa [mul_comm] using ((eq_div_iff kn).mp E).symm
  have R:(∑i,∑j,g i j*d i)=(K:ℝ)*(∑i,r i*d i):=by simp_rw [←Finset.sum_mul,row,mul_assoc,←Finset.mul_sum]
  have T:(∑i,∑j,g i j*d j)=(K:ℝ)*(∑i,r i*d i):=by rw [sum_comm];convert R using 1;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw [sym]
  have P(i j):pairDef w p i j=vpair r a i j-(g i j*d i+g i j*d j)-vpair r p i j:=by
    unfold pairDef angularDefect vpair;dsimp only [g,d,r,a];ring
  have cs: (∑i,r i*d i)=(∑i,r i*p i)-(∑i,r i*a i):=by simp only [d,mul_sub,sum_sub_distrib]
  simp only [P,sum_add_distrib,sum_sub_distrib];rw [R,T,cs];unfold levelYang;ring
theorem level_budget_bins {N M K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w){p:Fin N→ℝ}(hp:allowed p)(q:Fin N→Option (Fin M)){η:ℝ}(ep:0<η)
    (close:∀k,∀i∈binFiber q (some k),∀j∈binFiber q (some k),|rpart w i-rpart w j|≤1)
    (interior:∀k,∀i∈binFiber q (some k),∀j∈binFiber q (some k),|p i+p j|≤Real.pi/2-η):
    localCurv η/8*(∑k:Fin M,∑i∈binFiber q (some k),∑j∈binFiber q (some k),((p i-apart w i)+(p j-apart w j))^2)≤2*(levelYang K (rpart w) (apart w)-levelYang K (rpart w) p):=by
  rw [←level_defect_sum kp S p]
  have H(k:Fin M)(i:Fin N)(hi:i∈binFiber q (some k))(j:Fin N)(hj:j∈binFiber q (some k)):
      localCurv η/8*((p i-apart w i)+(p j-apart w j))^2≤pairDef w p i j:=by
    have s:|orderedGap (rpart w) i j|≤1:=by rw [level_true_gap kp S,abs_abs];exact close k i hi j hj
    have D:=angularDefect_strong s (halfangles S i j) (allowed_pair hp i j) ep (interior k i hi j hj)
    unfold pairDef;convert D using 2;ring
  have h:=sum_le_sum (s:=univ) (fun k _=>sum_le_sum (s:=binFiber q (some k)) (fun i hi=>sum_le_sum (s:=binFiber q (some k)) (fun j hj=>H k i hi j hj)))
  simp only [←mul_sum] at h
  exact h.trans (drop_cross_bins q (pairDef w p) (fun i j=>angularDefect_nonneg _ (halfangles S i j) (allowed_pair hp i j)))

#print axioms level_budget_bins
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
