import AdS4CFT3.TwistedFlavorOriginalVectorWeight
/-!
# Exact cancellation of all long-range contributions to the selected handle

The four chiral factors give four copies of the positive part of the
signed radial separation. The two vector nodes, with the actual squared
denominator, subtract exactly four. The remaining row normalization
cancels the Cartan determinant, including its diagonal term.
The large-rank result is the *original* genus-three handle on genuine
vacua, reduced to one diagonal wall force and a signed five-channel
short-distance observable. No vector norm, Cartan, Jacobian or
long-range linear term remains to be matched.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Filter Chamber Chamber.Homotopy Independent Baryonic Physical RadialBethe
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def pairDiskKernel (p : Region) (q d s : ℝ) : ℝ :=
  chiralLog p q (-s)-4*Real.log ‖node d (-s)‖

def genuineDiskPair {N:ℕ} (p:Region) (w:Point N) (i j:Fin N) : ℝ :=
  pairDiskKernel p (apart w i+apart w j) (apart w j-apart w i) |rpart w j-rpart w i|

def diskPairSum {N:ℕ} (p:Region) (w:Point N) : ℝ :=
  ∑ i,∑ j∈univ.erase i,genuineDiskPair p w i j

theorem cancel_pair_linear {N k:ℕ} {p:Region} {w:Point N} {η:ℝ}
    (hk:0<k) (S:State p (levelTime k hk) η w) {i j:Fin N} (ij:i≠j) :
    Real.log ‖physicalMatter k p η w i j‖=4*rpart w i+
      (2*Real.log ‖vectorAt (hol (physicalPoint k η w)) i j‖+genuineDiskPair p w i j) := by
  rw [physical_matter_short k S,genuine_vector_short hk S ij]
  unfold genuineDiskPair pairDiskKernel;ring

theorem row_linear_cancellation {N k:ℕ} {p:Region} {w:Point N} {η:ℝ}
    (hk:0<k) (S:State p (levelTime k hk) η w) (i:Fin N) :
    (∑ j∈univ.erase i,Real.log ‖physicalMatter k p η w i j‖)+4*rpart w i=
      (N:ℝ)*(4*rpart w i)+2*(∑ j∈univ.erase i,Real.log ‖vectorAt (hol (physicalPoint k η w)) i j‖)+
        ∑ j∈univ.erase i,genuineDiskPair p w i j := by
  have e:=sum_congr rfl (fun j (hj:j∈univ.erase i)=>cancel_pair_linear hk S (ne_of_mem_erase hj).symm)
  rw [e,sum_add_distrib,sum_add_distrib,←mul_sum]
  have z := sum_erase_add (f:=fun _ : Fin N=>4*rpart w i) univ (mem_univ i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  simp only [sum_const,nsmul_eq_mul,←mul_sum]
  linarith only [z]

theorem physical_remainder_is_short {N k:ℕ} {p:Region} {w:Point N} {η:ℝ}
    (hk:0<k) (S:State p (levelTime k hk) η w) :
    handleRemainder k p η w=diskPairSum p w := by
  have rows := congrArg (fun f:Fin N→ℝ=>∑ i,f i) (funext (row_linear_cancellation hk S))
  simp only [sum_add_distrib,←mul_sum] at rows
  unfold handleRemainder diskPairSum
  rw [genuine_denominator_log hk S]
  linarith only [rows]

theorem genuine_short_handle_law {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (hη:Independent.allowed p η)
    (w:(N:ℕ)→Point N) (S:∀ n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n=>(Real.log ‖physicalHandle k p η (w n)‖-
      (absoluteSelfForce p (w n)+diskPairSum p (w n)))/sizeScale n) atTop (𝓝 0) := by
  have h := genuine_selected_handle_reduction hk ha hb hη w S
  exact h.congr (fun n=>by rw [physical_remainder_is_short hk (S n)])

#print axioms physical_remainder_is_short
#print axioms genuine_short_handle_law
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
