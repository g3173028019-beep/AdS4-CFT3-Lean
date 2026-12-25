import AdS4CFT3.TwistedVectorLogBound
import AdS4CFT3.TwistedVacuumExpCloud

/-! The exact vector-log contribution to any vanishing selected microscopic
set has vanishing N√N weight as soon as its genuine chiral clearance cost
does. The crowd estimate used below is the independent true-vacuum one. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Finset Filter
open scoped Topology

def selectedMass {N:ℕ}(U:Fin N→Finset (Fin N)):ℝ:=∑i,((U i).card:ℝ)
def selectedEdgeLog {N:ℕ}(w:Point N)(U:Fin N→Finset (Fin N)):ℝ:=
  ∑i,∑j∈U i,Real.log (1/repulsionE w i j)
def selectedVectorLog {N:ℕ}(w:Point N)(U:Fin N→Finset (Fin N)):ℝ:=
  ∑i,∑j∈U i,|shortLog (apart w j-apart w i) (|rpart w i-rpart w j|)|
def scaleV (N:ℕ):ℝ:=(N:ℝ)*Real.sqrt N

theorem selectedMass_nonneg {N:ℕ}(U:Fin N→Finset (Fin N)):0≤selectedMass U:=by
  unfold selectedMass;positivity

theorem selectedVector_nonneg {N:ℕ}(w:Point N)(U:Fin N→Finset (Fin N)):
    0≤selectedVectorLog w U:=by unfold selectedVectorLog;positivity

theorem selectedEdge_nonneg {N:ℕ}{w:Point N}(S:State 1 w)(U:Fin N→Finset (Fin N)):
    0≤selectedEdgeLog w U:=by
  unfold selectedEdgeLog
  apply sum_nonneg;intro i _
  apply sum_nonneg;intro j _
  apply Real.log_nonneg
  exact (le_div_iff₀ (repulsionE_pos S i j)).mpr (by rw [one_mul]; exact min_le_left ..)

theorem selected_vector_bound {N:ℕ}{w:Point N}(S:State 1 w)(U:Fin N→Finset (Fin N))
    (hdiag:∀i j,j∈U i→i≠j)(hnear:∀i j,j∈U i→|rpart w i-rpart w j|≤1)
    (hM:0<selectedMass U):
    selectedVectorLog w U≤selectedMass U*(vectorConst+2+
      Real.log (1+(∑i,localCrowd w i)/selectedMass U))+selectedEdgeLog w U:=by
  have H:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=U i) (fun j hj=>vector_log_cost S (hdiag i j hj) (hnear i j hj)))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul] at H
  have e:=AdS4CFT3.TwistedVectorEntropy.selected_pair_entropy U (localCrowd w)
    (fun i j h=>(hdiag i j h).symm) (fun i=>(localCrowd_pos w i).le) hM
  unfold selectedVectorLog selectedMass selectedEdgeLog at *
  linarith

theorem selected_zero {N:ℕ}(w:Point N)(U:Fin N→Finset (Fin N))(h: selectedMass U=0):
    selectedVectorLog w U=0 := by
  have hu(i:Fin N):U i=∅:=by
    apply card_eq_zero.mp
    have H:((U i).card:ℝ)=0:=
      (sum_eq_zero_iff_of_nonneg (fun _ _=>Nat.cast_nonneg _)).1 h i (mem_univ i)
    exact_mod_cast H
  simp [selectedVectorLog,hu]

theorem vector_sparse_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))
    (U:∀N,Fin N→Finset (Fin N))
    (hdiag:∀N i j,j∈U N i→i≠j)(hnear:∀N i j,j∈U N i→|rpart (w N) i-rpart (w N) j|≤1)
    (hM:Tendsto (fun N=>selectedMass (U N)/scaleV N) atTop (𝓝 0))
    (hE:Tendsto (fun N=>selectedEdgeLog (w N) (U N)/scaleV N) atTop (𝓝 0)):
    Tendsto (fun N=>selectedVectorLog (w N) (U N)/scaleV N) atTop (𝓝 0) := by
  let C:=1+max 0 (cloudBound 1)
  let x:=fun N=>selectedMass (U N)/scaleV N
  have cp:0<C:=by unfold C; positivity
  have hx0:Tendsto x atTop (𝓝 0):=hM
  have hxlog:Tendsto (fun N=>x N*Real.log (x N)) atTop (𝓝 0):=
    by simpa [Function.comp_def] using Real.continuous_mul_log.continuousAt.tendsto.comp hx0
  have hxsmall : ∀ᶠ N in atTop, x N≤1 := hx0.eventually_le_const (by norm_num : (0:ℝ)<1)
  have H: Tendsto (fun N=>x N*(vectorConst+2+Real.log (1+C))-x N*Real.log (x N)+
       selectedEdgeLog (w N) (U N)/scaleV N) atTop (𝓝 0):=by
    simpa using ((hx0.mul_const (vectorConst+2+Real.log (1+C))).sub hxlog).add hE
  apply squeeze_zero' (.of_forall (fun N=>div_nonneg (selectedVector_nonneg _ _) (by unfold scaleV;positivity))) _ H
  filter_upwards [eventually_gt_atTop (0:ℕ),hxsmall] with N hN hx1
  have vp:0<scaleV N:=by unfold scaleV;positivity
  have hE0:0≤selectedEdgeLog (w N) (U N)/scaleV N:=div_nonneg (selectedEdge_nonneg (S N) _) vp.le
  by_cases hm:selectedMass (U N)=0
  · rw [selected_zero _ _ hm]
    have hxz:x N=0:=by unfold x; rw [hm,zero_div]
    rw [hxz];simp;exact hE0
  have Mp:0<selectedMass (U N):=lt_of_le_of_ne (selectedMass_nonneg _) (Ne.symm hm)
  have xp:0<x N:=div_pos Mp vp
  let B:=∑i,localCrowd (w N) i
  have c0:0≤B:=sum_nonneg (fun i _=>(localCrowd_pos (w N) i).le)
  have crowd:B/scaleV N≤C:=by
    unfold B scaleV C
    exact (actual_total_crowd (S N) hN).trans (add_le_add le_rfl (le_max_right ..))
  have l:Real.log (1+B/selectedMass (U N))≤Real.log (1+C)-Real.log (x N):=by
    rw [←Real.log_div (by positivity) xp.ne']
    apply Real.log_le_log (by positivity)
    apply (le_div_iff₀ xp).mpr
    have eq:(1+B/selectedMass (U N))*x N=x N+B/scaleV N:=by
      unfold x;field_simp [Mp.ne',vp.ne']
    rw [eq]
    linarith
  have h := selected_vector_bound (S N) (U N) (hdiag N) (hnear N) Mp
  have h' := div_le_div_of_nonneg_right h vp.le
  rw [add_div, mul_div_assoc] at h'
  have h'': selectedVectorLog (w N) (U N)/scaleV N ≤
      x N*(vectorConst+2+Real.log (1+B/selectedMass (U N)))+selectedEdgeLog (w N) (U N)/scaleV N := by
    convert h' using 1 <;> unfold x B <;> ring
  clear h'
  -- Keep both powers of the logarithmic correction multiplied by selected mass.
  have H': x N*(vectorConst+2+Real.log (1+B/selectedMass (U N))) ≤ x N*(vectorConst+2+(Real.log (1+C)-Real.log (x N))) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl l) xp.le
  linarith only [h'',H']

#print axioms vector_sparse_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
