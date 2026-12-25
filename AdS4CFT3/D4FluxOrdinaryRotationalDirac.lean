import AdS4CFT3.D4FluxRaritaOrdinaryComponentReduction

/-! # The intrinsic ordinary sphere Dirac as the orbital rotation sum

The actual first-order geometric Dirac on a tangent jet is equal to
½Σ_ij γ_iγ_j (n_i∂_j−n_j∂_i)−7/2. This is derived from the
ambient Clifford anticommutator and the projected tangent frame,
not supplied as a spectral table or an abstract orbital generator.
It is the identity needed to obtain Green symmetry from genuine
measure-preserving rotations and constant skew bivectors. -/
noncomputable section
namespace AdS4CFT3.D4FluxOrdinaryRotationalDirac
open D4FluxAmbientSphereCliffordSplit
variable {S:Type*} [AddCommGroup S] [Module ℂ S]

def orbital (G:Gamma S) (n:X) (J:Axis→S):S:=
  (1/2:ℂ) • (∑i:Axis,∑j:Axis,G i (G j (n i • J j-n j • J i)))
def spinD (G:Gamma S) (n:X) (w:S) (J:Axis→S):S:=
  ∑i,intrinsic G n i (J i+(1/2:ℂ) • intrinsic G n i w)
theorem orbital_eq (G:Gamma S) (H:full G) (n:X) (J:Axis→S)
    (hJ:(∑i,n i • J i)=0):orbital G n J=normal G n (∑j,G j (J j)):=by
  let A:=∑i:Axis,∑j:Axis,n i • G i (G j (J j))
  let B:=∑i:Axis,∑j:Axis,n j • G i (G j (J i))
  have flip:B=∑i:Axis,∑j:Axis,n i • G j (G i (J j)):=Finset.sum_comm
  have E:A+B=0:=by
    rw [flip]
    change (∑i:Axis,∑j:Axis,n i • G i (G j (J j)))+
      (∑i:Axis,∑j:Axis,n i • G j (G i (J j)))=0
    simp only [←Finset.sum_add_distrib,←smul_add]
    have Q:(∑i:Axis,∑j:Axis,n i • (G i (G j (J j))+G j (G i (J j))))=
        (2:ℂ) • (∑i,n i • J i):=by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl;intro i _
      have P:(∑j:Axis,n i • (G i (G j (J j))+G j (G i (J j))))=n i • ((2:ℂ) • J i):=by
        rw [Finset.sum_eq_single i]
        · rw [H i i];simp
        · intro j _ hj;rw [H i j];simp [Ne.symm hj]
        · simp
      rw [P,smul_comm]
    rw [Q,hJ,smul_zero]
  have D:A=normal G n (∑j,G j (J j)):=by
    simp only [A,←map_sum,←Finset.smul_sum,←normal_apply]
  have Z:B= -A:=by rw [eq_neg_iff_add_eq_zero,add_comm];exact E
  have F:orbital G n J=(1/2:ℂ) • (A-B):=by
    simp only [orbital,A,B,map_sub,map_smul,Finset.sum_sub_distrib]
  rw [F,Z,sub_neg_eq_add,←two_smul ℂ,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul,D]
theorem projected_angular (G:Gamma S) (H:full G) (n:X) (hn:unit n) (w:S)
    (J:Axis→S) (hJ:(∑i,n i • J i)=0):
    spinD G n w J=orbital G n J-(7/2:ℂ) • w:=by
  have E:(∑i,intrinsic G n i (J i))=normal G n (∑i,G i (J i)):=by
    simp only [intrinsic_apply,←map_sum,tangent_apply,Finset.sum_sub_distrib]
    have Z:(∑i,n i • normal G n (J i))=normal G n (∑i,n i • J i):=by simp [map_sum,map_smul]
    rw [Z,hJ,map_zero,sub_zero]
  simp only [spinD,map_add,map_smul,Finset.sum_add_distrib,←Finset.smul_sum,E,
    intrinsic_clifford_trace G H n hn,orbital_eq G H n J hJ]
  module

theorem TT_orbital {G:Gamma S} {n:X}
    (d:D4FluxRaritaOrdinaryComponentReduction.TTJet G n)
    (H:full G) (hn:unit n) (a:Axis):
    D4FluxRaritaOrdinaryComponentReduction.raritaD d a=
      orbital G n (fun i=>d.J i a)-(7/2:ℂ) • d.w a:=by
  rw [D4FluxRaritaOrdinaryComponentReduction.TT_connection_difference]
  exact projected_angular G H n hn _ _ (d.radial_zero a)
end D4FluxOrdinaryRotationalDirac
#print axioms AdS4CFT3.D4FluxOrdinaryRotationalDirac.TT_orbital
