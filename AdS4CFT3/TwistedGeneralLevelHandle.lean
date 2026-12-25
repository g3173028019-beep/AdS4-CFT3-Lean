import AdS4CFT3.TwistedGeneralLevelWeight
import AdS4CFT3.TwistedHandleRemoveCutoff
/-! The true general-level positive handle has exactly two surviving
microscopic pair log sums; diagonal and determinant are subextensive. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset
open scoped Topology
theorem level_actual_handle_decompose {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w):
    Real.log ‖handleAt K (hol (shiftPoint (levelShift K) w))‖/scaleV N=
      2*(Real.log ‖(jMatrix K (G (hol w))).det‖/scaleV N+
        actualDiagonal w/scaleV N+
        offdiagLog w (chiralAngle w) 2 -2*offdiagLog w (vectorAngle w) 1) := by
  let f:=fun i j:Fin N=>shortLog (chiralAngle w i j) (2*|rpart w i-rpart w j|)
  let g:=fun i j:Fin N=>shortLog (vectorAngle w i j) (|rpart w i-rpart w j|)
  have hf:∀i j,f i j=f j i:=by
    intro i j;unfold f chiralAngle;rw [add_comm (apart w i),abs_sub_comm]
  have hg:∀i j,g i j=g j i:=by
    intro i j;unfold g vectorAngle shortLog
    rw [abs_sub_comm (rpart w j) (rpart w i),show apart w i-apart w j= -(apart w j-apart w i) by ring,RadialBethe.node_neg_norm]
  rw [shifted_hol,handle_rotate _ (Complex.exp_ne_zero _) (level_shift_phase K kp),level_actual_weight_log kp S]
  unfold actualDiagonal offdiagLog
  change 2*(Real.log ‖(jMatrix K (G (hol w))).det‖+(∑i:Fin N,Real.log (2*Real.cos (2*apart w i)))+
    ∑i:Fin N,∑j:Fin N,if i < j then 2*f i j-4*g i j else 0)/scaleV N=_
  have H:∀i j:Fin N,(if i < j then 2*f i j-4*g i j else 0)=
      2*(if i < j then f i j else 0)-4*(if i < j then g i j else 0):=by intros;split_ifs <;>ring
  simp_rw [H,sum_sub_distrib,←mul_sum]
  rw [show (∑i:Fin N,∑j:Fin N,if i=j then 0 else
      shortLog (chiralAngle w i j) (2*|rpart w i-rpart w j|))=2*(∑i:Fin N,∑j:Fin N,if i < j then f i j else 0)
        from ordered_sum_eq_double f hf]
  rw [show (∑i:Fin N,∑j:Fin N,if i=j then 0 else
      shortLog (vectorAngle w i j) (1*|rpart w i-rpart w j|))=2*(∑i:Fin N,∑j:Fin N,if i < j then g i j else 0) by
        simp only [one_mul];exact ordered_sum_eq_double g hg]
  ring

theorem level_actual_handle_from_kernels (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))(c v:ℝ)
    (hc:Tendsto (fun N=>offdiagLog (w N) (chiralAngle (w N)) 2) atTop (𝓝 c))
    (hv:Tendsto (fun N=>offdiagLog (w N) (vectorAngle (w N)) 1) atTop (𝓝 v)):
    Tendsto (fun N=>Real.log ‖handleAt K (hol (shiftPoint (levelShift K) (w N)))‖/scaleV N) atTop (𝓝 (2*(c-2*v))) := by
  have H:=(((level_actual_determinant_negligible K kp w S).add (level_actual_diagonal_negligible K kp w S)).add hc).sub (hv.const_mul 2)
  have lim:=H.const_mul 2
  simp only [zero_add] at lim
  apply lim.congr
  intro N
  exact (level_actual_handle_decompose kp (S N)).symm


#print axioms level_actual_handle_from_kernels
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
