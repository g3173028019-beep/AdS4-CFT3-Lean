import AdS4CFT3.TwistedVacuumAngularCurvature
import AdS4CFT3.TwistedVacuumBinning
/-! # The true angular suboptimality is an exact sum of convexity defects
This finite identity exposes the microscopic information discarded by
the plain saddle inequality. It uses both the actual radial Bethe force
equation and symmetry of the double sum; no holder of a limiting angular
law is needed. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
def pairDef {N:ℕ}(w:Point N)(p:Fin N→ℝ)(i j:Fin N):ℝ:=
  angularDefect (orderedGap (rpart w) i j) (apart w i+apart w j) (p i+p j)
theorem defect_sum {N:ℕ}{w:Point N}(S:State 1 w)(p:Fin N→ℝ):
    (∑i,∑j,pairDef w p i j)=2*(yangYang (rpart w) (apart w)-yangYang (rpart w) p):=by
  let r:=rpart w;let a:=apart w;let d:=fun i=>p i-a i
  let g:=fun i j=>A (orderedGap r i j) (a i+a j)
  have sym(i j):g i j=g j i:=by dsimp [g];rw [gap_symm,add_comm]
  have G(i j):g i j=A (r i-r j) (a i+a j):=by unfold g orderedGap;split_ifs;rfl;rw [←neg_sub (r i) (r j),A_even]
  have row(i): (∑j,g i j)=r i:=by simp_rw [G];simpa [r,a] using (real_eq S i).symm
  have R:(∑i,∑j,g i j*d i)=∑i,r i*d i:=by simp_rw [←Finset.sum_mul,row]
  have T:(∑i,∑j,g i j*d j)=∑i,r i*d i:=by rw [sum_comm];convert R using 1;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw [sym]
  have P(i j):pairDef w p i j=vpair r a i j-(g i j*d i+g i j*d j)-vpair r p i j:=by
    unfold pairDef angularDefect vpair;dsimp only [g,d,r,a];ring
  have cs: (∑i,r i*d i)=(∑i,r i*p i)-(∑i,r i*a i):=by simp only [d,mul_sub,sum_sub_distrib]
  simp only [P,sum_add_distrib,sum_sub_distrib];rw [R,T,cs];unfold yangYang;ring
theorem budget_bins {N M:ℕ}{w:Point N}(S:State 1 w){p:Fin N→ℝ}(hp:allowed p)(q:Fin N→Option (Fin M)){η:ℝ}(ep:0<η)
    (close:∀k,∀i∈binFiber q (some k),∀j∈binFiber q (some k),|rpart w i-rpart w j|≤1)
    (interior:∀k,∀i∈binFiber q (some k),∀j∈binFiber q (some k),|p i+p j|≤Real.pi/2-η):
    localCurv η/8*(∑k:Fin M,∑i∈binFiber q (some k),∑j∈binFiber q (some k),((p i-apart w i)+(p j-apart w j))^2)≤2*(yangYang (rpart w) (apart w)-yangYang (rpart w) p):=by
  rw [←defect_sum S p]
  have H(k:Fin M)(i:Fin N)(hi:i∈binFiber q (some k))(j:Fin N)(hj:j∈binFiber q (some k)):
      localCurv η/8*((p i-apart w i)+(p j-apart w j))^2≤pairDef w p i j:=by
    have s:|orderedGap (rpart w) i j|≤1:=by rw [true_gap S,abs_abs];exact close k i hi j hj
    have D:=angularDefect_strong s (halfangles S i j) (allowed_pair hp i j) ep (interior k i hi j hj)
    unfold pairDef;convert D using 2;ring
  have h:=sum_le_sum (s:=univ) (fun k _=>sum_le_sum (s:=binFiber q (some k)) (fun i hi=>sum_le_sum (s:=binFiber q (some k)) (fun j hj=>H k i hi j hj)))
  simp only [←mul_sum] at h
  exact h.trans (drop_cross_bins q (pairDef w p) (fun i j=>angularDefect_nonneg _ (halfangles S i j) (allowed_pair hp i j)))
#print axioms budget_bins
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

