import AdS4CFT3.TwistedABJMMicroscopicDiskReflection
import AdS4CFT3.TwistedABJMSplitAnnulusCutoff
import AdS4CFT3.TwistedABJMSplitSignedRowTransfer
/-! # Original finite-rank localized magnetic responses, fully assembled
The input consists only of regular physical pair holonomies. Their
complex logarithmic response is reduced exactly to the two absolute
radial-distance disk kernels. The diagonal force approximation is
subsequent, not inserted into this exact identity. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Complex Finset
open AdS4CFT3.Twisted.RadialBethe
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open AdS4CFT3.Twisted.CyclicSector.MagneticLattice

theorem negative_radial_fold_nz {θ t:ℝ}(N:node θ t≠0):node θ (-|t|)≠0:=by
  rcases le_total t 0 with h|h
  · simpa only [abs_of_nonpos h,neg_neg] using N
  · rw [abs_of_nonneg h]
    intro z
    have E:=modulus_flip θ t
    rw [z,norm_zero,mul_zero] at E
    exact N (norm_eq_zero.mp E)

theorem reverse_chiral_nz {θ t:ℝ}(N:node (2*π-θ) t≠0):node θ t≠0:=by
  intro z
  have H:=node_angle_reverse_norm θ t
  rw [z,norm_zero] at H
  exact N (norm_eq_zero.mp H)

theorem folded_pair_chords_regular (α β η q t:ℝ)
    (R:∀a,1-Complex.exp (Complex.I*((chirality a:ℂ)*physicalPairHolonomy η q t+
      (physicalChemical α β η a:ℂ)))≠0):
    node (lowLeft α q) (-|t|)≠0 ∧ node (lowRight α q) (-|t|)≠0 ∧
    node (highLeft β q) (-|t|)≠0 ∧ node (highRight β q) (-|t|)≠0:=by
  have ⟨a,b,c,d⟩:=actual_pair_chord_nodes α β η q t
  have U:=R 0;have V:=R 1;have W:=R 2;have Z:=R 3
  rw [a] at U
  rw [b] at V
  rw [c] at W
  rw [d] at Z
  exact ⟨by simpa only [abs_neg] using negative_radial_fold_nz (reverse_chiral_nz V),
    by simpa only [abs_neg] using negative_radial_fold_nz (reverse_chiral_nz U),
    negative_radial_fold_nz W,negative_radial_fold_nz Z⟩

theorem pair_chord_diff_exact_disk (α β η q t:ℝ)
    (R:∀a,1-Complex.exp (Complex.I*((chirality a:ℂ)*physicalPairHolonomy η q t+
      (physicalChemical α β η a:ℂ)))≠0):
    let A:=physicalChemical α β η
    let V:=physicalPairHolonomy η q t
    physicalChordLog A V 0-physicalChordLog A V 1= -(firstKernel α q |t|) ∧
    physicalChordLog A V 2-physicalChordLog A V 3= -(secondKernel β q |t|):=by
  obtain ⟨A,B,C,D⟩:=folded_pair_chords_regular α β η q t R
  have ⟨Z,W⟩:=original_split_response_folds_to_disk α β η q t R A B C D
  have ⟨U,V⟩:=pair_split_response_exact (physicalChemical α β η) (physicalPairHolonomy η q t) R
  exact ⟨U.symm.trans Z,V.symm.trans W⟩

def actualPairWeights {n:ℕ}(α β η:ℝ)(r x:Fin n→ℝ):Fin 4→ℂ:=
  productWeights (fun i j=>physicalWeight (fun a=>(physicalChemical α β η a:ℂ))
    (physicalPairHolonomy η (x i+x j) (r j-r i)))
def magneticSplitDir (b:Bool):FluxVector:=if b then firstSplit else secondSplit

theorem exact_physical_full_split_sum {n:ℕ}(b:Bool)(α β η:ℝ)(r x:Fin n→ℝ)
    (R:∀i j a,1-Complex.exp (Complex.I*((chirality a:ℂ)*physicalPairHolonomy η (x i+x j) (r j-r i)+
      (physicalChemical α β η a:ℂ)))≠0):
    Real.log ‖fluxResponse (actualPairWeights α β η r x) (magneticSplitDir b)‖=
      -(∑i,∑j,splitKernel b α β (x i+x j) (radialDistance r i j)):=by
  have ⟨A,B⟩:=all_pair_split_response_exact (physicalChemical α β η)
    (fun i j=>physicalPairHolonomy η (x i+x j) (r j-r i)) R
  unfold actualPairWeights magneticSplitDir
  cases b
  · simp only [Bool.false_eq_true,if_false]
    rw [B,←sum_neg_distrib]
    apply sum_congr rfl;intro i _
    rw [←sum_neg_distrib]
    apply sum_congr rfl;intro j _
    exact (pair_chord_diff_exact_disk α β η (x i+x j) (r j-r i) (R i j)).2
  · simp only [if_true]
    rw [A,←sum_neg_distrib]
    apply sum_congr rfl;intro i _
    rw [←sum_neg_distrib]
    apply sum_congr rfl;intro j _
    exact (pair_chord_diff_exact_disk α β η (x i+x j) (r j-r i) (R i j)).1

theorem exact_split_normalized_decomposition {n:ℕ}(b:Bool)(α β η:ℝ)(r x:Fin n→ℝ)
    (R:∀i j a,1-Complex.exp (Complex.I*((chirality a:ℂ)*physicalPairHolonomy η (x i+x j) (r j-r i)+
      (physicalChemical α β η a:ℂ)))≠0):
    Real.log ‖fluxResponse (actualPairWeights α β η r x) (magneticSplitDir b)‖/pairScale n=
      -(splitOff b α β r x+diagonalMoment b α β x):=by
  rw [exact_physical_full_split_sum b α β η r x R]
  have E (i:Fin n):
      (∑j,splitKernel b α β (x i+x j) (radialDistance r i j))=
      (∑j∈univ.erase i,splitKernel b α β (x i+x j) (radialDistance r i j))+
      diagonalSource b α β (2*x i):=by
    rw [←sum_erase_add univ (fun j=>splitKernel b α β (x i+x j) (radialDistance r i j)) (mem_univ i)]
    congr 1
    rw [show x i+x i=2*x i by ring,show radialDistance r i i=0 by simp [radialDistance]]
    cases b
    · exact (disk_split_zero_distance (α:=α) (β:=β) (q:=2*x i)).2
    · exact (disk_split_zero_distance (α:=α) (β:=β) (q:=2*x i)).1
  simp_rw [E,Finset.sum_add_distrib]
  unfold splitOff diagonalMoment pairScale canonicalScale
  ring

#print axioms exact_split_normalized_decomposition
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

