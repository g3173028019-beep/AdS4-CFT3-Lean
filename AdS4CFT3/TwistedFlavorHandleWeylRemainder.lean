import AdS4CFT3.TwistedFlavorHandleFiniteBand
/-!
# A single Weyl cost controls every ultraviolet matter row

At very short separations even the *signed* matter force is dominated by
the positive handle pressure. All four chiral disk norms are at most 2.
It follows that the only required small-separation uniform-integrability
estimate is a scalar Weyl chord cost; no separate tail hypothesis for
each of the four potentially singular chiral factors is required.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Filter Independent Baryonic RadialBethe Chamber Chamber.Homotopy
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def weylChordCost {n:ℕ} (w:Point n) (i j:Fin n) : ℝ :=
  Real.log 2-Real.log ‖node (apart w j-apart w i) (-|rpart w j-rpart w i|)‖
def nearMass {n:ℕ} (w:Point n) (δ:ℝ) (g:Fin n→Fin n→ℝ) : ℝ :=
  (∑i,∑j∈univ.erase i,if |rpart w j-rpart w i|≤δ then g i j else 0)/sizeScale n

theorem all_chiral_rows_by_weyl {n k:ℕ} (hk:0<k) {p:Region} {η:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) {i j:Fin n} (ij:i≠j) :
    genuineDiskPair p w i j+|signedPairAt p w i j|≤8*weylChordCost w i j := by
  let s:=|rpart w j-rpart w i|;let q:=apart w i+apart w j;let d:=apart w j-apart w i
  have sp:0<s:=abs_pos.mpr (sub_ne_zero.mpr ((strict_order hk S).injective.ne ij.symm))
  have cap(θ:ℝ):Real.log ‖node θ (-s)‖≤Real.log 2:=
    Real.log_le_log (norm_pos_iff.mpr (node_nonzero_radial θ (neg_ne_zero.mpr sp.ne'))) (node_max_two θ sp.le)
  have K:genuineDiskPair p w i j≤4*weylChordCost w i j:=by
    change pairDiskKernel p q d s≤4*(Real.log 2-Real.log ‖node d (-s)‖)
    unfold pairDiskKernel chiralLog;linarith only [cap (aMinus p q),cap (aPlus p q),cap (cPlus p q),cap (cMinus p q)]
  have F:|signedPairAt p w i j|≤genuineDiskPair p w i j:=original_force_dominated hk S ij
  linarith only [K,F]

theorem true_small_window_cost {n k:ℕ} (hk:0<k) {p:Region} {η:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) (δ:ℝ) :
    nearMass w δ (fun i j=>genuineDiskPair p w i j+|signedPairAt p w i j|)≤
      8*nearMass w δ (weylChordCost w) := by
  let small:=fun i j:Fin n=>|rpart w j-rpart w i|≤δ
  let X:=fun i j=>if small i j then genuineDiskPair p w i j+|signedPairAt p w i j| else 0
  let Y:=fun i j=>if small i j then weylChordCost w i j else 0
  have B(i j:Fin n)(h:j∈univ.erase i):X i j≤8*Y i j:=by
    unfold X Y;split_ifs;exact all_chiral_rows_by_weyl hk S (ne_of_mem_erase h).symm;norm_num
  have z:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ.erase i) (fun j hj=>B i j hj))
  simp only [←mul_sum] at z
  apply (div_le_div_of_nonneg_right z (show 0≤sizeScale n by dsimp [sizeScale];positivity)).trans_eq
  dsimp only [nearMass,X,Y,small];ring

#print axioms true_small_window_cost
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
