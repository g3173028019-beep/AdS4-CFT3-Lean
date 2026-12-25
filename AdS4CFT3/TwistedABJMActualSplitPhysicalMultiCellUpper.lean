import AdS4CFT3.TwistedABJMActualSplitPhysicalMarkedCellSharp
import AdS4CFT3.TwistedABJMActualSplitPhysicalUnconstrainedSaddle
/-! # Global original saddle recovery upper bound from separated trial cells

The real trial is a finite ordered union of uniform physical
lattice cells, reindexed by an exact equivalence with the
original finite color labels. Actual marks may vary arbitrarily.
Each diagonal cell uses true cyclic Jensen and the exact cubic
kernel mass at its exact mean angle. Between distinct cells the
true wall-uniform exponential bound pays at most 8 N² e^-G
for guard separation G. The original radial minimum compares
to this trial and its long-range step cancels on radial order.
No uniform angular regularity or local physical root lattice
is needed. The physical CS term is retained exactly.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset
open AdS4CFT3.Twisted
variable {N k:ℕ} {A B d:ℝ}

theorem actual_split_physical_trial_cell_pairs_upper{C:Type*}[Fintype C]
    (m:C→ℕ)(hm:∀c,0<m c)(e:(Σc:C,Fin (m c))≃Fin N)
    (P:actualSplitNaturalParameters A B)(x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N A B)(base s:C→ℝ)(s0:∀c,0<s c)
    (G:ℝ)
    (Mesh:∀c i,x (e ⟨c,i⟩)=base c+s c*(i.val:ℝ))
    (Sep:∀c q:C,c≠q→∀i j,G≤|x (e ⟨c,i⟩)-x (e ⟨q,j⟩)|):
    actualSplitPhysicalPairEnergy A B x δ≤
      (∑c:C,(m c:ℝ)*(actualSplitPhysicalKernel A B (actualSplitMarkedMean (fun i=>δ (e ⟨c,i⟩))) 0+
        bethePoly (actualSplitCenteredCharges A B) (actualSplitMarkedMean (fun i=>δ (e ⟨c,i⟩)))/(2*Real.pi*s c)))+
      8*(N:ℝ)^2*Real.exp (-G):=by
  let I:=Σc:C,Fin (m c)
  let f(i j:I):ℝ:=actualSplitPhysicalKernel A B (actualPairedAngleAvg δ (e i) (e j))
    (actualPairedRadialDiff x (e i) (e j))
  have E:actualSplitPhysicalPairEnergy A B x δ=∑i:I,∑j:I,f i j:=by
    unfold actualSplitPhysicalPairEnergy
    calc
      _=∑i:I,∑j:Fin N,actualSplitPhysicalKernel A B (actualPairedAngleAvg δ (e i) j)
          (actualPairedRadialDiff x (e i) j):=(Equiv.sum_comp e _).symm
      _=_:=Finset.sum_congr rfl fun i _=>(Equiv.sum_comp e _).symm
  have Bnd(i j:I):f i j≤(if i.1=j.1 then f i j else 0)+8*Real.exp (-G):=by
    by_cases H:i.1=j.1
    · rw [if_pos H];exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg H,zero_add]
      have K: f i j≤8*Real.exp (-|x (e j)-x (e i)|):=
        (actual_split_physical_kernel_bounds P (actual_split_paired_angle_allowed_avg A B δ OK (e i) (e j)) _).2
      have R:G≤|x (e j)-x (e i)|:=by rw [abs_sub_comm];exact Sep i.1 j.1 H i.2 j.2
      exact K.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [R])) (by norm_num))
  have U:(Fintype.card I:ℝ)=(N:ℝ):=by
    have C:=Fintype.card_congr e
    rw [Fintype.card_fin] at C
    exact_mod_cast C
  have Diag(c:C)(i:Fin (m c)):(∑q:I,if c=q.1 then f ⟨c,i⟩ q else 0)=
      ∑j:Fin (m c),f ⟨c,i⟩ ⟨c,j⟩:=by
    rw [Fintype.sum_sigma]
    calc
      _=∑j:Fin (m c),if c=(⟨c,j⟩:I).1 then f ⟨c,i⟩ ⟨c,j⟩ else 0:=by
        apply Finset.sum_eq_single c
        · intro q _ h; simp [h.symm]
        · intro h;exact False.elim (h (mem_univ _))
      _=_:=by simp
  have Z:(∑i:I,∑j:I,if i.1=j.1 then f i j else 0)=
      ∑c:C,∑i:Fin (m c),∑j:Fin (m c),f ⟨c,i⟩ ⟨c,j⟩:=by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun c _=>Finset.sum_congr rfl fun i _=>Diag c i
  have Gc(c:C):(∑i:Fin (m c),∑j:Fin (m c),f ⟨c,i⟩ ⟨c,j⟩)≤
      (m c:ℝ)*(actualSplitPhysicalKernel A B (actualSplitMarkedMean (fun i=>δ (e ⟨c,i⟩))) 0+
        bethePoly (actualSplitCenteredCharges A B) (actualSplitMarkedMean (fun i=>δ (e ⟨c,i⟩)))/(2*Real.pi*s c)):=by
    have T:=actual_split_marked_lattice_pair_sharp P (hm c) (fun i=>δ (e ⟨c,i⟩))
      (fun i=>OK (e ⟨c,i⟩)) (s0 c)
    have W(i j:Fin (m c)):f ⟨c,i⟩ ⟨c,j⟩=actualSplitPhysicalKernel A B ((δ (e ⟨c,i⟩)+δ (e ⟨c,j⟩))/2)
        (s c*(j.val:ℝ)-s c*(i.val:ℝ)):=by
      unfold f actualPairedAngleAvg actualPairedRadialDiff
      rw [Mesh c i,Mesh c j,show base c+s c*(j.val:ℝ)-(base c+s c*(i.val:ℝ))=
        s c*(j.val:ℝ)-s c*(i.val:ℝ) by ring]
    simp only [W]
    exact T
  have L:(∑i:I,∑j:I,f i j)≤(∑i:I,∑j:I,((if i.1=j.1 then f i j else 0)+8*Real.exp (-G))):=
    Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>Bnd i j
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,U,Z] at L
  rw [E]
  have H:=Finset.sum_le_sum (s:=(univ:Finset C)) (fun c _=>Gc c)
  linarith

theorem actual_split_physical_original_recovery_cells_upper{C:Type*}[Fintype C]
    (hN:0<N)(hk:0<k)(m:C→ℕ)(hm:∀c,0<m c)(e:(Σc:C,Fin (m c))≃Fin N)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)
    (S:ActualSplitControlledSaddle N k A B d)
    (x:ActualPairedRealPoint N)(Ord:Monotone x)(base s:C→ℝ)(s0:∀c,0<s c)
    (G:ℝ)
    (Mesh:∀c i,x (e ⟨c,i⟩)=base c+s c*(i.val:ℝ))
    (Sep:∀c q:C,c≠q→∀i j,G≤|x (e ⟨c,i⟩)-x (e ⟨q,j⟩)|):
    actualSplitPhysicalRenorm k A B d (actualSplitPhysicalRadialPoint hN S) S.δ≤
      (∑c:C,(m c:ℝ)*(actualSplitPhysicalKernel A B (actualSplitMarkedMean (fun i=>S.δ (e ⟨c,i⟩))) 0+
        bethePoly (actualSplitCenteredCharges A B) (actualSplitMarkedMean (fun i=>S.δ (e ⟨c,i⟩)))/(2*Real.pi*s c)))+
      8*(N:ℝ)^2*Real.exp (-G)-
        (k:ℝ)/(2*Real.pi)*(∑i:Fin N,(d+S.δ i)*x i):=by
  have H:=actual_split_physical_trial_cell_pairs_upper m hm e P x S.δ (actual_split_saddle_allowed S) base s s0 G Mesh Sep
  have R:actualSplitPhysicalRenorm k A B d (actualSplitPhysicalRadialPoint hN S) S.δ≤
    actualSplitPhysicalRenorm k A B d x S.δ:=(actual_split_physical_original_global_saddle hN hk P D S).1 x
  rw [actual_split_physical_renorm_exact k P x S.δ (actual_split_saddle_allowed S),
    actual_equal_step_defect_zero_sorted _ Ord,zero_add] at R
  linarith

#print axioms actual_split_physical_original_recovery_cells_upper
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
